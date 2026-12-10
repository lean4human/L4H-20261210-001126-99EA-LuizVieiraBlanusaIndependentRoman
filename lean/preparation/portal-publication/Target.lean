import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Sym.Sym2
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The weight condition uses the closed neighborhood and counts positive open neighbors. -/
def lvIsRomanDom (k : ℕ) (f : V → ℕ) : Prop :=
  (∀ v, f v ≤ k + 1) ∧
    ∀ v, f v < k → k + ((G.neighborFinset v).filter (fun u => 0 < f u)).card ≤
      f v + ∑ u ∈ G.neighborFinset v, f u

def lvIsIndepRomanDom (k : ℕ) (f : V → ℕ) : Prop :=
  lvIsRomanDom G k f ∧ ∀ u v, 0 < f u → 0 < f v → ¬ G.Adj u v

def lvRomanWeight (f : V → ℕ) : ℕ := ∑ v, f v

noncomputable def lvGammaRoman (k : ℕ) : ℕ :=
  sInf {w | ∃ f, lvIsRomanDom G k f ∧ lvRomanWeight f = w}

noncomputable def lvIndepRoman (k : ℕ) : ℕ :=
  sInf {w | ∃ f, lvIsIndepRomanDom G k f ∧ lvRomanWeight f = w}

variable {W : Type} [DecidableEq W] (blk : Fin 10 → W) (lnk : ℕ → Fin 8 → W)

def lvBlanusaA : W := blk 0
def lvBlanusaB : W := blk 6
def lvBlanusaC : W := blk 3
def lvBlanusaD : W := blk 9

def lvBlanusaX (j : ℕ) : W := lnk j 0
def lvBlanusaW (j : ℕ) : W := lnk j 2
def lvBlanusaY (j : ℕ) : W := lnk j 5
def lvBlanusaZ (j : ℕ) : W := lnk j 7

/-- The first ten-vertex block in Figure 5. -/
def lvBlanusaBlockOneEdges : Finset (Sym2 W) :=
  {s(blk 0, blk 1), s(blk 1, blk 2), s(blk 2, blk 3), s(blk 3, blk 9), s(blk 9, blk 8), s(blk 8, blk 7),
   s(blk 7, blk 6), s(blk 6, blk 4), s(blk 4, blk 0), s(blk 1, blk 7), s(blk 2, blk 5), s(blk 5, blk 8),
   s(blk 4, blk 5)}

/-- The second ten-vertex block in Figure 5. -/
def lvBlanusaBlockTwoEdges : Finset (Sym2 W) :=
  {s(blk 0, blk 1), s(blk 1, blk 3), s(blk 1, blk 2), s(blk 2, blk 8), s(blk 2, blk 5), s(blk 0, blk 4),
   s(blk 4, blk 6), s(blk 4, blk 5), s(blk 5, blk 7), s(blk 3, blk 7), s(blk 7, blk 9), s(blk 6, blk 8),
   s(blk 8, blk 9)}

/-- One copy of the eight-vertex block in Figure 5(c). -/
def lvBlanusaLinkEdges (j : ℕ) : Finset (Sym2 W) :=
  {s(lnk j 0, lnk j 1), s(lnk j 1, lnk j 2), s(lnk j 2, lnk j 4), s(lnk j 4, lnk j 7), s(lnk j 7, lnk j 6),
   s(lnk j 6, lnk j 5), s(lnk j 5, lnk j 3), s(lnk j 3, lnk j 0), s(lnk j 1, lnk j 6), s(lnk j 3, lnk j 4)}

def lvBlanusaBlockEdges (t : ℕ) : Finset (Sym2 W) :=
  if t = 1 then lvBlanusaBlockOneEdges blk else lvBlanusaBlockTwoEdges blk

def lvBlanusaLinkVerts (j : ℕ) : Finset W :=
  (univ : Finset (Fin 8)).image (lnk j)

def lvBlanusaLinkGraphEdges (i : ℕ) : Finset (Sym2 W) :=
  lvBlanusaLinkEdges lnk (i - 1) ∪ lvBlanusaLinkEdges lnk i ∪
    {s(lvBlanusaW lnk (i - 1), lvBlanusaY lnk i), s(lvBlanusaZ lnk (i - 1), lvBlanusaX lnk i)}

def lvBlanusaVerts (blk : Fin 10 → W) (lnk : ℕ → Fin 8 → W) : ℕ → Finset W
  | 0 => (univ : Finset (Fin 10)).image blk
  | 1 => (univ : Finset (Fin 10)).image blk ∪ lvBlanusaLinkVerts lnk 1
  | 2 => (univ : Finset (Fin 10)).image blk ∪ lvBlanusaLinkVerts lnk 1 ∪ lvBlanusaLinkVerts lnk 2
  | i + 3 =>
    lvBlanusaVerts blk lnk (i + 1) ∪ (lvBlanusaLinkVerts lnk (i + 2) ∪ lvBlanusaLinkVerts lnk (i + 3))

/-- The two base cases and the recursive attachment in §4. -/
def lvBlanusaEdges (blk : Fin 10 → W) (lnk : ℕ → Fin 8 → W) (t : ℕ) : ℕ → Finset (Sym2 W)
  | 0 => lvBlanusaBlockEdges blk t
  | 1 =>
    if t = 1 then lvBlanusaBlockEdges blk t ∪ lvBlanusaLinkEdges lnk 1 ∪
      {s(lvBlanusaC blk, lvBlanusaY lnk 1), s(lvBlanusaD blk, lvBlanusaX lnk 1),
       s(lvBlanusaA blk, lvBlanusaZ lnk 1), s(lvBlanusaB blk, lvBlanusaW lnk 1)}
    else lvBlanusaBlockEdges blk t ∪ lvBlanusaLinkEdges lnk 1 ∪
      {s(lvBlanusaB blk, lvBlanusaW lnk 1), s(lvBlanusaA blk, lvBlanusaZ lnk 1),
       s(lvBlanusaC blk, lvBlanusaY lnk 1), s(lvBlanusaD blk, lvBlanusaX lnk 1)}
  | 2 =>
    if t = 1 then lvBlanusaBlockEdges blk t ∪ lvBlanusaLinkEdges lnk 1 ∪ lvBlanusaLinkEdges lnk 2 ∪
      {s(lvBlanusaC blk, lvBlanusaY lnk 1), s(lvBlanusaD blk, lvBlanusaX lnk 1),
       s(lvBlanusaW lnk 1, lvBlanusaY lnk 2), s(lvBlanusaZ lnk 1, lvBlanusaX lnk 2),
       s(lvBlanusaA blk, lvBlanusaZ lnk 2), s(lvBlanusaB blk, lvBlanusaW lnk 2)}
    else lvBlanusaBlockEdges blk t ∪ lvBlanusaLinkEdges lnk 1 ∪ lvBlanusaLinkEdges lnk 2 ∪
      {s(lvBlanusaB blk, lvBlanusaW lnk 2), s(lvBlanusaA blk, lvBlanusaZ lnk 2),
       s(lvBlanusaC blk, lvBlanusaY lnk 1), s(lvBlanusaD blk, lvBlanusaX lnk 1),
       s(lvBlanusaZ lnk 1, lvBlanusaX lnk 2), s(lvBlanusaW lnk 1, lvBlanusaY lnk 2)}
  | i + 3 =>
    (lvBlanusaEdges blk lnk t (i + 1) \
      {s(lvBlanusaA blk, lvBlanusaZ lnk (i + 1)), s(lvBlanusaB blk, lvBlanusaW lnk (i + 1))}) ∪
      lvBlanusaLinkGraphEdges lnk (i + 3) ∪
      {s(lvBlanusaW lnk (i + 1), lvBlanusaY lnk (i + 2)), s(lvBlanusaZ lnk (i + 1), lvBlanusaX lnk (i + 2)),
       s(lvBlanusaA blk, lvBlanusaZ lnk (i + 3)), s(lvBlanusaB blk, lvBlanusaW lnk (i + 3))}

abbrev lvBlanusaSnark (t i : ℕ) : SimpleGraph {v // v ∈ lvBlanusaVerts blk lnk i} :=
  SimpleGraph.fromRel fun u v => s(u.1, v.1) ∈ lvBlanusaEdges blk lnk t i

/-- Every injective, disjoint labeling gives the same two families up to isomorphism. -/
def wishpool_target_prop : Prop :=
  ∀ (W : Type) [DecidableEq W] (blk : Fin 10 → W) (lnk : ℕ → Fin 8 → W),
    Function.Injective blk →
    (∀ j p j' p', lnk j p = lnk j' p' → j = j' ∧ p = p') →
    (∀ p j q, blk p ≠ lnk j q) →
    ∀ t i k : ℕ, (t = 1 ∨ t = 2) → 1 ≤ i → 2 ≤ k →
      lvGammaRoman (lvBlanusaSnark blk lnk t i) k = lvIndepRoman (lvBlanusaSnark blk lnk t i) k
