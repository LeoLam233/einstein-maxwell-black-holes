import TOD6_HORIZON_ACTUAL_SEPARATED_QUADRANT_CONNECTED_SHRINK

open Set Filter Metric
open scoped Topology
namespace EMClassification
noncomputable section
variable {X : Type*} [TopologicalSpace X]
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The connected smaller chart patch is exactly intersection with a
smaller ambient neighborhood. It is therefore cofinal in the
original chosen side, not just a connected subset approaching it. -/
theorem original_corner_written_quadrant_cofinal_connected_refinements
    (E : OpenPartialHomeomorph X (Y × (ℝ × ℝ)))
    (p : X) (hp : p ∈ E.source)
    (V : Set X) (hV : ∀ x ∈ E.source, x ∈ V ↔ E x ∈ originalCornerPositiveQuadrant)
    (U : Set X) (hU : U ∈ 𝓝 p) :
    ∃ W ∈ 𝓝 p, W ⊆ U ∧ IsPreconnected (V ∩ W) := by
  let z := E p
  have hz : z ∈ E.target := E.map_source hp
  have hU' : U ∈ 𝓝 (E.symm z) := by rwa [E.left_inv hp]
  have hC' := E.symm.continuousOn.continuousAt (E.open_target.mem_nhds hz)
  obtain ⟨r,hr,hSmall⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (E.open_target.mem_nhds hz) (hC'.tendsto hU'))
  have hR : ball z r ⊆ E.target := fun y hy => (hSmall hy).1
  have hConn := original_corner_same_quadrant_patch_preconnected E z r hR
  have hs : E.source ∈ 𝓝 p := E.open_source.mem_nhds hp
  have hCont := E.continuousOn.continuousAt hs
  have hP : E ⁻¹' ball z r ∈ 𝓝 p := hCont.tendsto (ball_mem_nhds z hr)
  let W := E.source ∩ E ⁻¹' ball z r
  have hWN : W ∈ 𝓝 p := inter_mem hs hP
  have hWsub : W ⊆ U := by
    intro x hx
    have hh := (hSmall hx.2).2
    change E.symm (E x) ∈ U at hh
    rwa [E.left_inv hx.1] at hh
  have hEq : V ∩ W = E.symm '' (ball z r ∩ originalCornerPositiveQuadrant) := by
    ext x
    constructor
    · rintro ⟨hx,hS,hB⟩
      exact ⟨E x,⟨hB,(hV x hS).mp hx⟩,E.left_inv hS⟩
    · rintro ⟨y,⟨hy,hq⟩,rfl⟩
      have hyT := hR hy
      have hyS := E.symm.map_source hyT
      refine ⟨(hV _ hyS).mpr ?_,hyS,?_⟩
      · rwa [E.right_inv hyT]
      · change E (E.symm y) ∈ ball z r
        rwa [E.right_inv hyT]
  exact ⟨W,hWN,hWsub,hEq.symm ▸ hConn⟩

end
end EMClassification
#print axioms EMClassification.original_corner_written_quadrant_cofinal_connected_refinements
