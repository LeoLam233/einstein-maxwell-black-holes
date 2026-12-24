import TOD4_GLOBAL_ERNS_TWIST_PRIMITIVE_R3
import TOD2_NORM_SAME_ORIENTATION_TWIST_TIME_RESCALE_R6
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3300000
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

omit [IsManifold STModel ∞ M] in
def knActualOrientationOnIdenticalOriginalRegion {D D':Set M} (eq:D'=D) (o:ActualOrientationOn D):ActualOrientationOn D' where
  sign:=o.sign
  continuous p:=by rw [eq];exact o.continuous p
  sign_unit p x hx hy:=o.sign_unit p x hx (eq ▸ hy)
  transitions p q y hy hp hq:=o.transitions p q y (eq ▸ hy) hp hq

theorem kn_actual_written_Hodge_of_a_real_constant_multiple_of_the_same_original_two_form_is_its_same_constant_multiple_without_any_orientation_choice
    (g F:FourMatrix) (s c:ℝ):physicalPointDual g (c • F) s=c • physicalPointDual g F s:=by
  unfold physicalPointDual
  rw [Matrix.mul_smul,Matrix.smul_mul]
  ext i j
  change (s*Real.sqrt (-g.det)/2)*(∑a:Ix4,∑b:Ix4,leviCivita i j a b*(c*((g⁻¹*F)*(g⁻¹).transpose) a b))=
    c*((s*Real.sqrt (-g.det)/2)*(∑a:Ix4,∑b:Ix4,leviCivita i j a b*((g⁻¹*F)*(g⁻¹).transpose) a b))
  let R:Ix4→Ix4→ℝ:=fun a b=>((g⁻¹*F)*(g⁻¹).transpose) a b
  have total:(∑a:Ix4,∑b:Ix4,leviCivita i j a b*(c*R a b))=c*∑a:Ix4,∑b:Ix4,leviCivita i j a b*R a b:=by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  change (s*Real.sqrt (-g.det)/2)*(∑a:Ix4,∑b:Ix4,leviCivita i j a b*(c*R a b))=c*((s*Real.sqrt (-g.det)/2)*(∑a:Ix4,∑b:Ix4,leviCivita i j a b*R a b))
  rw [total];ring

omit [IsManifold STModel ∞ M] in
theorem kn_actual_the_true_spacetime_Hodge_commutes_with_constant_multiples_of_its_original_field_keeping_the_same_orientation_sign_in_every_original_chart
    {D:Set M} (o:ActualOrientationOn D) (g F:MetricField M) (c:ℝ) (x:M):
    actualOrientedDual o g (fun y=>c • F y) x=c • actualOrientedDual o g F x:=by
  let z:=extChartAt STModel x x
  have slots:coordTensor (fun y=>c • F y) x z=c • coordTensor F x z:=by ext i j;rfl
  let L:TVec x→L[ℝ]SpaceTimeModel:=mfderiv STModel STModel (extChartAt STModel x) x
  let ret:FourMatrix→(TVec x→L[ℝ]TVec x→L[ℝ]ℝ):=fun B=>∑i:Ix4,∑j:Ix4,B i j • ((axisRead i).comp L).smulRight ((axisRead j).comp L)
  change ret (physicalPointDual (coordTensor g x z) (coordTensor (fun y=>c • F y) x z) (o.sign x z))=c • ret (physicalPointDual (coordTensor g x z) (coordTensor F x z) (o.sign x z))
  rw [slots,kn_actual_written_Hodge_of_a_real_constant_multiple_of_the_same_original_two_form_is_its_same_constant_multiple_without_any_orientation_choice]
  simp only [ret,Matrix.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul]

theorem kn_actual_retiming_the_true_stationary_field_retains_the_exact_linear_factor_in_the_genuine_spacetime_exterior_of_its_metric_covector
    (H:ClassificationInput (M:=M) (S:=S)) (α:ℝ) (x:M):
    actualExteriorOne (fun z=>H.g z (α • H.T z)) x=α • actualExteriorOne (fun z=>H.g z (H.T z)) x:=by
  let A:ActualCovector M:=fun z=>H.g z (H.T z)
  let e:=extChartAt STModel x
  let J:TVec x→L[ℝ]SpaceTimeModel:=mfderiv STModel STModel e x
  let Z:=actualCovectorChart A x
  have d:DifferentiableAt ℝ Z (e x):=actualPhysicalOneCoord_differentiable H H.g H.g_smooth x (e x) (e.map_source (mem_extChartAt_source x))
  have h:actualCovectorChart (fun z=>H.g z (α • H.T z)) x=α • Z:=by
    funext y
    ext w
    change H.g _ (α • H.T _) _=α*H.g _ (H.T _) _
    rw [map_smul];rfl
  ext u v
  change actualExteriorOne (fun z=>H.g z (α • H.T z)) x u v=α*actualExteriorOne A x u v
  rw [actualExteriorOne_eval,actualExteriorOne_eval,h]
  change fderiv ℝ (α • Z) (e x) (J u) (J v)-fderiv ℝ (α • Z) (e x) (J v) (J u)=
    α*(fderiv ℝ Z (e x) (J u) (J v)-fderiv ℝ Z (e x) (J v) (J u))
  rw [(d.hasFDerivAt.const_smul α).fderiv]
  change α*(fderiv ℝ Z (e x) (J u) (J v))-α*(fderiv ℝ Z (e x) (J v) (J u))=_
  ring

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_true_spacetime_Hodge_commutes_with_constant_multiples_of_its_original_field_keeping_the_same_orientation_sign_in_every_original_chart
#print axioms EMClassification.Tod3.Recovery.kn_actual_retiming_the_true_stationary_field_retains_the_exact_linear_factor_in_the_genuine_spacetime_exterior_of_its_metric_covector
