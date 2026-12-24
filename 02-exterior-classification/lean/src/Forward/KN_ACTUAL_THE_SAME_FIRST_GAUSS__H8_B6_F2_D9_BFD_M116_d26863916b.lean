import TOD2_FORWARD_KN_ACTUAL_ZERO_DIRAC_DEFECT_IN_THE_ORIGINAL_GAUSS_BOOK_IDENTIFIES_THE_PHYSICAL_DIVERGENCE_FREE_MAXWELL_CURRENT_AND_BOTH_TRUE_DIAGONAL_GRADIENTS_RAW_M116
import TOD2_FORWARD_KN_ACTUAL_THE_METRIC_DUAL_OF_THE_SAME_PHYSICAL_MAXWELL_DIVERGENCE_FIELD_TRANSFERS_UNCHANGED_FROM_EACH_NATIVE_CENTER_TO_EVERY_POINT_OF_EACH_ORIGINAL_SPATIAL_CHART_RAW_M116
import TOD2_FORWARD_KN_ACTUAL_THE_GENUINE_FINITE_SIDE_OF_THE_ORIGINAL_CONNECTED_SECTION_SELECTS_THE_NONNEGATIVE_DIRAC_GAP_AND_ITS_POSITIVE_LOGARITHMI_HACA50766BB_M116
namespace EMClassification.Tod3.Recovery
open Set Filter Function MeasureTheory Tod4 RestHarmonic SpinClifford SpinEnd PairedGeometry SwitchedFlux Matrix
open EMClassification.PairedFlux
open scoped Topology ContDiff BigOperators Manifold ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem kn_actual_the_physical_unreflected_Gauss_and_Killing_data_of_a_genuine_finite_face_choose_the_global_radial_logarithm_and_metric_Maxwell_gradient_without_a_cylinder_exhaustion_or_any_separate_unsigned_gap_equation
    {Y:Type*} [TopologicalSpace Y] (conn:IsPreconnected (Set.univ:Set Y)) {A:ActualSpatialMetricAtlas Y}
    {t R:Y→ℝ} {E Z:RestActualSpatialDivergenceField A} (G:ActualUnreflectedPhysicalPairedGeometry t R E Z)
    (K:Y→M3) (sq:∀x,matrixSq (K x)=(G.S x).K₂)
    (p N:Y→ℝ) (registered:∀x,(G.S x).p=p x ∧ (G.S x).n=N x)
    (pd:∀x,actualNativeFrameD (A.metric x) (p ∘ (A.chart x).symm) (A.chart x x)=
      (G.S x).n • G.fE x-cross3 (G.X x) (G.S x).magnetic)
    (nd:∀x,actualNativeFrameD (A.metric x) (N ∘ (A.chart x).symm) (A.chart x x)=
      (G.S x).p • G.fE x-matrixAt (K x) (G.X x)-G.b x • (G.S x).magnetic-
        pRaw (G.S x).a (G.S x).j (G.S x).E₁ (G.S x).B₁-((G.S x).n/2) • cross3 (G.X x) (G.S x).c)
    (s:∀x i j,A.metric x (A.chart x x) i j=A.metric x (A.chart x x) j i)
    (pos:∀x (v:Tangent),v≠0→0<spinPhysicalQuadratic (A.metric x (A.chart x x)) v)
    (zero:∀x,(G.S x).K₂=0 ∧ (G.S x).E₁=0 ∧ (G.S x).B₁=0 ∧ (G.S x).c=0 ∧ (G.S x).magnetic=0)
    (ps:restActualSpatialWrittenSmooth A p) (ns:restActualSpatialWrittenSmooth A N)
    (np:∀x,0<N x)
    (inner:ℕ→Y) (trace:Tendsto (N ∘ inner) atTop (𝓝 0)) (far:∃x,0<p x):
    let α:=fun (q:Y) (y:SpaceModel)=>(N ((A.chart q).symm y))⁻¹ • fderiv ℝ (p ∘ (A.chart q).symm) y
    (∀x,K x=0 ∧ E.divergence x=0) ∧ ∃d:ℝ,0≤d ∧
      (∀x,(p x)^2-(N x)^2=d^2 ∧ 0<p x) ∧
      (∀q y,y∈(A.chart q).target→HasFDerivAt ((fun x=>Real.log (p x+N x)) ∘ (A.chart q).symm) (α q y) y) ∧
      ∀q y,y∈(A.chart q).target→∀i:Ix3,α q y (endUnitAxis i)=∑j:Ix3,A.metric q y i j*E.vector q y j:=by
  intro α
  have point:=kn_actual_the_same_physical_unreflected_Dirac_geometry_after_zero_spin_price_makes_its_own_electric_current_divergence_free_and_reads_both_Killing_scalar_derivatives_in_its_original_metric G K sq p N registered pd nd s pos zero
  obtain ⟨pjet,njet,flat⟩:=kn_actual_the_original_two_Killing_scalar_covectors_of_a_positive_lapse_fix_one_genuine_Maxwell_covector_on_all_targets_without_any_independently_supplied_one_form A E p N ps ns np
    (fun x=>(point x).2.2.2.1) (fun x=>(point x).2.2.2.2)
  obtain ⟨d,d₀,rad,jet⟩:=kn_actual_on_the_same_connected_physical_section_one_inward_sequence_along_which_the_actual_lapse_tends_to_zero_and_the_two_genuine_scalar_equations_fix_a_single_positive_logarithmic_branch_in_every_original_chart conn A p N ps α pjet njet np inner trace far
  exact ⟨fun x=>⟨(point x).1,(point x).2.1⟩,d,d₀,rad,jet,flat⟩
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_physical_unreflected_Gauss_and_Killing_data_of_a_genuine_finite_face_choose_the_global_radial_logarithm_and_metric_Maxwell_gradient_without_a_cylinder_exhaustion_or_any_separate_unsigned_gap_equation
