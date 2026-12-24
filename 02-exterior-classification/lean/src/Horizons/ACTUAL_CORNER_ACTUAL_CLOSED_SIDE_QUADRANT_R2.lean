import TOD6_HORIZON_ACTUAL_CORNER_EXACT_QUADRANT_CLOSURE_R2
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

open Set Filter Function
open scoped Topology
namespace EMClassification

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A genuine physical local homeomorphism sends the actual closed
side to the closed quadrant, as closure in the same original
chart. The proof does not assign a new label at the intersection. -/
theorem original_corner_actual_closed_side_reads_same_quadrant
    (E : OpenPartialHomeomorph X (Y × (ℝ × ℝ))) (W : Set X)
    (hW : ∀ x ∈ E.source, x ∈ W ↔ E x ∈ originalCornerOpenQuadrant)
    {p : X} (hp : p ∈ E.source) :
    p ∈ closure (W∩E.source) ↔ E p ∈ originalCornerClosedQuadrant := by
  constructor
  · intro h
    have : NeBot (𝓝[W∩E.source] p) := mem_closure_iff_nhdsWithin_neBot.mp h
    have hCont := E.continuousOn.continuousAt (E.open_source.mem_nhds hp)
    have hClosed : IsClosed (originalCornerClosedQuadrant : Set (Y × (ℝ × ℝ))) :=
      (isClosed_le continuous_const (continuous_fst.comp continuous_snd)).inter
        (isClosed_le continuous_const (continuous_snd.comp continuous_snd))
    have ht : Tendsto E (𝓝[W∩E.source] p) (𝓝 (E p)) :=
      hCont.tendsto.mono_left nhdsWithin_le_nhds
    apply hClosed.mem_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hq := (hW x hx.2).mp hx.1
    exact ⟨hq.1.le,hq.2.le⟩
  · intro h
    let S := E.target ∩ originalCornerOpenQuadrant
    have hT : E p ∈ E.target := E.map_source hp
    have hCl := (original_corner_quadrant_closure_in_open_target E.target E.open_target hT).mpr h
    have : NeBot (𝓝[S] (E p)) := mem_closure_iff_nhdsWithin_neBot.mp hCl
    have hC := E.symm.continuousOn.continuousAt (E.open_target.mem_nhds hT)
    have hP : Tendsto E.symm (𝓝[S] (E p)) (𝓝 p) := by
      have hh : Tendsto E.symm (𝓝[S] (E p)) (𝓝 (E.symm (E p))) :=
        hC.tendsto.mono_left nhdsWithin_le_nhds
      simpa only [E.left_inv hp] using hh
    apply mem_closure_of_tendsto hP
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hzS : E.symm z ∈ E.source := E.symm.map_source hz.1
    refine ⟨(hW (E.symm z) hzS).mpr ?_,hzS⟩
    rw [E.right_inv hz.1]
    exact hz.2

end EMClassification
#print axioms EMClassification.original_corner_actual_closed_side_reads_same_quadrant
