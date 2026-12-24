import CAUSAL
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

open Set
open scoped Topology

namespace EMClassification

variable {X : Type*} [TopologicalSpace X] [ChartedSpace SpaceTimeModel X]

/-- The concrete sheet charts are the actual coordinate balls in the
original base topology. In particular any genuine neighborhood refines
to an open simply connected actual chart piece. -/
theorem actualCover_localSimplyConnectedChart (x : X) (U : Set X)
    (hU : IsOpen U) (hx : x ∈ U) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ SimplyConnectedSpace W := by
  let e := chartAt SpaceTimeModel x
  let V := e.target ∩ e.symm ⁻¹' U
  have hV : IsOpen V := e.continuousOn_symm.isOpen_inter_preimage e.open_target hU
  have hxs : x ∈ e.source := mem_chart_source SpaceTimeModel x
  have hxV : e x ∈ V := by
    refine ⟨e.map_source hxs,?_⟩
    change e.symm (e x) ∈ U
    rwa [e.left_inv hxs]
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hxV)
  let B := Metric.ball (e x) r
  let W := e.source ∩ e ⁻¹' B
  have hW : IsOpen W := e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  have hxW : x ∈ W := ⟨hxs,Metric.mem_ball_self hr⟩
  have hWU : W ⊆ U := by
    intro y hy
    have hh : e.symm (e y) ∈ U := (hb hy.2).2
    rwa [e.left_inv hy.1] at hh
  have hImg : e '' W = B := by
    apply Set.Subset.antisymm
    · rintro _ ⟨y,hy,rfl⟩
      exact hy.2
    · intro z hz
      have hzt : z ∈ e.target := (hb hz).1
      refine ⟨e.symm z,⟨e.map_target hzt,?_⟩,e.right_inv hzt⟩
      change e (e.symm z) ∈ B
      rwa [e.right_inv hzt]
  let f : W ≃ₜ B := e.homeomorphOfImageSubsetSource (fun _ h => h.1) hImg
  let _ : ContractibleSpace B :=
    (convex_ball (e x) r).contractibleSpace ⟨e x,Metric.mem_ball_self hr⟩
  exact ⟨W,hW,hxW,hWU,f.toHomotopyEquiv.simplyConnectedSpace_iff.mpr inferInstance⟩

end EMClassification

#print axioms EMClassification.actualCover_localSimplyConnectedChart
