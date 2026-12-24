import TOD4_TOD5_S1_ACTUAL_THE_RECENTERED_LARGE_EXACT_RECTANGLE_READS_THE_SAME_SHORT_VISIBLE_QUOTIENT_WITHOUT_PRESCRIBED_ROOT_RANGES_R2

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology ContDiff
noncomputable section

set_option maxHeartbeats 2000000 in
/-- Turn the exact positive-gap description on a shrunk transverse screen
into *the closure of the same visible quotient*. The boundary of the
larger artificial time rectangle is immaterial. At a true regular
collapse the density is supplied in that same selected open side. -/
theorem actualS1_local_positive_gap_in_a_true_quotient_chart_reads_the_closed_visible_base_without_any_redefined_quotient
    {Q : Type*} [TopologicalSpace Q] (D : Set Q)
    (V W : Set SpaceModel) (Wo : IsOpen W) (WV : W⊆V)
    (β : V→Q) (BE : Topology.IsOpenEmbedding β)
    (h : SpaceModel→ℝ) (HC : ContinuousOn h W)
    (simple : ∀ y∈W,h y=0→DifferentiableAt ℝ h y∧fderiv ℝ h y≠0)
    (read : ∀ y : V,y.val∈W→(β y∈D↔0<h y.val))
    (x : V) (X : x.val∈W) :
    β x ∈ closure D ↔ 0≤h x.val := by
  rw [actualS1_open_true_transverse_chart_reads_the_actual_relative_visible_closure β BE D x]
  constructor
  · intro A
    by_contra H
    have hx : h x.val<0 := lt_of_not_ge H
    have E : ∀ᶠ z in 𝓝 x.val,z∈W∧h z<0 :=
      (Wo.eventually_mem X).and
        (((HC x.val X).continuousAt (Wo.mem_nhds X)).tendsto.eventually (isOpen_Iio.eventually_mem hx))
    have E' : ∀ᶠ z : V in 𝓝 x,z.val∈W∧h z.val<0 := continuous_subtype_val.continuousAt.tendsto.eventually E
    obtain ⟨w,W',Y⟩ := mem_closure_iff_nhds.mp A _ E'
    exact (not_lt_of_ge W'.2.le) ((read w W'.1).mp Y)
  · intro H
    have C := (actualS1_genuine_open_positive_gap_has_exact_closed_visible_base_in_the_same_window W Wo h HC simple x.val X).mpr H
    apply mem_closure_iff_nhds.mpr
    intro O O₀
    rw [nhds_subtype_eq_comap] at O₀
    obtain ⟨P,P₀,PO⟩ := mem_comap.mp O₀
    obtain ⟨y,Y,YP⟩ := mem_closure_iff_nhds.mp C P P₀
    let z : V := ⟨y,WV YP.1⟩
    exact ⟨z,PO Y,(read z YP.1).mpr YP.2⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_local_positive_gap_in_a_true_quotient_chart_reads_the_closed_visible_base_without_any_redefined_quotient
