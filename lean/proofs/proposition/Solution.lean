-- trureturing-ref: b253d330cf4d798996da941c53ba792e34f46e40
import Target
import D5.S3.Combinatorics.Graph.Domination.LuizVieiraBlanusaIndependentRoman

open D5.S3.Combinatorics.Graph.Domination.LuizVieiraBlanusaIndependentRoman

private theorem canonicalVerts_eq : ∀ i : ℕ,
    lvBlanusaVerts Vert.blk Vert.lnk i = verts i
  | 0 => by simp only [lvBlanusaVerts, verts]
  | 1 => by simp only [lvBlanusaVerts, verts, lvBlanusaLinkVerts, linkVerts]
  | 2 => by simp only [lvBlanusaVerts, verts, lvBlanusaLinkVerts, linkVerts]
  | i + 3 => by
    simp only [lvBlanusaVerts, verts, canonicalVerts_eq (i + 1),
      lvBlanusaLinkVerts, linkVerts]
termination_by i => i
decreasing_by omega

private theorem canonicalEdges_eq (t : ℕ) : ∀ i : ℕ,
    lvBlanusaEdges Vert.blk Vert.lnk t i = edges t i
  | 0 => by simp only [lvBlanusaEdges, edges] <;> rfl
  | 1 => by simp only [lvBlanusaEdges, edges] <;> rfl
  | 2 => by simp only [lvBlanusaEdges, edges] <;> rfl
  | i + 3 => by
    simp only [lvBlanusaEdges, edges, canonicalEdges_eq t (i + 1)] <;> rfl
termination_by i => i
decreasing_by omega

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  refine D5.S3.Combinatorics.Graph.Domination.LuizVieiraBlanusaIndependentRoman.result ?_
  intro t i k ht hi hk
  have hcanonical := h Vert Vert.blk Vert.lnk
    (fun _ _ heq => Vert.blk.inj heq)
    (fun _ _ _ _ heq => Vert.lnk.inj heq)
    (by
      intro p j q heq
      cases heq)
    t i k ht hi hk
  -- Abstract over the vertex finset as well as the edge finset so the
  -- dependent vertex type and its finite-graph instances move together.
  let P (vs : Finset Vert) (es : Finset (Sym2 Vert)) : Prop :=
    let G : SimpleGraph {v // v ∈ vs} :=
      SimpleGraph.fromRel fun u v => s(u.1, v.1) ∈ es
    gammaRoman G k = indepRoman G k
  have hp : P (lvBlanusaVerts Vert.blk Vert.lnk i)
      (lvBlanusaEdges Vert.blk Vert.lnk t i) := by
    simpa only [P, lvBlanusaSnark, lvGammaRoman, gammaRoman, lvIndepRoman, indepRoman,
      lvIsRomanDom, IsRomanDom, lvIsIndepRomanDom, IsIndepRomanDom,
      lvRomanWeight, weight] using hcanonical
  rw [canonicalVerts_eq i, canonicalEdges_eq t i] at hp
  exact hp
