-- trureturing-ref: b253d330cf4d798996da941c53ba792e34f46e40
import Target
import D5.S3.Combinatorics.Graph.Domination.LuizVieiraBlanusaIndependentRoman

open D5.S3.Combinatorics.Graph.Domination.LuizVieiraBlanusaIndependentRoman

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  refine D5.S3.Combinatorics.Graph.Domination.LuizVieiraBlanusaIndependentRoman.result ?_
  intro t i k ht hi hk
  exact h Vert Vert.blk Vert.lnk
    (fun _ _ heq => Vert.blk.inj heq)
    (fun _ _ _ _ heq => Vert.lnk.inj heq)
    (by
      intro p j q heq
      cases heq)
    t i k ht hi hk
