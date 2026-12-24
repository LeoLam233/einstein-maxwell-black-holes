import TOD6_OTHER_END_ACTUAL_CUT_TRANSVERSE_AXIS_FRAME
open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
theorem a_covector_normalized_on_a_chosen_transverse_column_annihilating_the_actual_spacelike_cut_jet_has_a_positive_metric_on_its_whole_nonzero_kernel
    {E V:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (A:E→L[ℝ]V) (hInj:Injective A) (n:V) (hTr:∀ x:E,A x≠n)
    (dim:Module.finrank ℝ (E×ℝ)=Module.finrank ℝ V) (N:V→L[ℝ]ℝ)
    (hN:N n=1) (ha:∀ v:E,N (A v)=0) (B:V→V→ℝ) (hSp:∀ v:E,v≠0 → 0<B (A v) (A v)):
    ∀ w:V,w≠0 → N w=0 → 0<B w w:=by
  obtain ⟨J,hJ⟩:=other_end_original_cut_tangent_plus_transverse_axis_equiv A hInj n hTr dim
  intro w hw hz
  obtain ⟨q,hq⟩:=J.surjective w
  have hr:w=A q.1+q.2 • n:=hq.symm.trans (hJ q)
  have ht:q.2=0:=by
    rw [hr,map_add,map_smul,ha,hN,smul_eq_mul,mul_one,zero_add] at hz
    exact hz
  rw [ht,zero_smul,add_zero] at hr
  have hv:q.1≠0:=by intro eq;apply hw;rw [hr,eq,map_zero]
  simpa only [hr] using hSp q.1 hv
end
end EMClassification
#print axioms EMClassification.a_covector_normalized_on_a_chosen_transverse_column_annihilating_the_actual_spacelike_cut_jet_has_a_positive_metric_on_its_whole_nonzero_kernel
