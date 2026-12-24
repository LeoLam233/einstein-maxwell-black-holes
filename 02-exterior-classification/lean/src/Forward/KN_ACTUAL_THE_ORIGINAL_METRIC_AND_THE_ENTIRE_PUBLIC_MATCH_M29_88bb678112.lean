import TOD2_FORWARD_KN_ACTUAL_NATIVE_TENSORS_AND_AXIS_POINTS_ARE_FIXED_BY_THE_REGISTERED_ROUND_LATITUDE_PULLS_ON_THE_ACTUAL_EXTERIOR_M27
import TOD2_FORWARD_KN_ACTUAL_NATIVE_INVERSE_METRIC_GENERATOR_AND_FARADAY_ARE_SUFFICIENT_FOR_PUBLIC_MATCH_M19
import integration_tod3.RestActualNativeSpacetimeTensorPull

/-! Source tensor components on the real nonpolar round chart suffice
for the complete global original matching statement. The axis and all
other physical derivative directions follow from the registered
diffeomorphism and smoothness of the actual two source fields. -/
namespace EMClassification.KNParameters
open Set Function Filter Topology TopologicalSpace KNConverse ConverseGlue Tod4 Tod3.ChartCovariance Tod3.RestHarmonic
open scoped ContDiff Manifold Topology Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

omit [IsManifold STModel ∞ M] in
theorem kn_actual_native_exterior_matrix_pull_evaluates_the_same_original_tensor_on_every_vector
    (f:E→M) (B:MetricField M) (z u v:E):
    chartB (restMassActualNativeSpacetimeTensorPull f B) z u v=
      B (f z) (mfderiv STModel STModel f z u) (mfderiv STModel STModel f z v) := by
  let J:E→L[ℝ]E:=mfderiv STModel STModel f z
  let R:ChartBilinear:=B (f z)
  let A:=chartB (restMassActualNativeSpacetimeTensorPull f B) z
  have ax (i j:Ix4):A (eAxis i) (eAxis j)=B (f z) (J (eAxis i)) (J (eAxis j)):=by
    rw [show A=chartB (restMassActualNativeSpacetimeTensorPull f B) z from rfl,chartB_axes]
    rfl
  change ∀i j,A (eAxis i) (eAxis j)=R (J (eAxis i)) (J (eAxis j)) at ax
  change A u v=R (J u) (J v)
  conv_lhs=>rw [←sum_smul_eAxis u,←sum_smul_eAxis v]
  conv_rhs=>rw [←sum_smul_eAxis u,←sum_smul_eAxis v]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,ax]

theorem kn_actual_nonpolar_round_inverse_of_the_original_metric_and_original_Maxwell_field_gives_global_published_matching
    (H:ClassificationInput (M:=M) (S:=S)) (p:KNParameters) (α θ:ℝ) (mag:p.magnetic=0)
    (norm:NormalizesAtEnd H α) :
    let P:=p.toPhysicalConverse
    let U:=knActualShiftedFourCartesianOpen P
    let h:=knActualQToShiftedCartesian P
    let q:=p.electric*Real.cos θ
    let b:=p.electric*Real.sin θ
    ∀C:ChartDiffeo H.outside (U:Set E),
      (∀x∈H.outside,mfderiv STModel STModel C.toFun x (α • H.T x)=eAxis 0)→
      (∀z:knActualNativeQRoom (knExteriorOpenRadial P),
        actualCoordinatePull h (restMassActualNativeSpacetimeTensorPull C.invFun H.g) z.val=actualKNWrittenMetric P z.val ∧
        actualCoordinatePull h (restMassActualNativeSpacetimeTensorPull C.invFun H.F) z.val=knActualExplicitQFaraday P.spin q b z.val)→
      MatchesElectricKNAt H p α θ := by
  intro P U h q b C gen polar
  have orig (B:MetricField M) (BC:SmoothTwoTensor B) (i j:Ix4):ContinuousOn
      (fun x=>restMassActualNativeSpacetimeTensorPull C.invFun B x i j) (U:Set E):=
    (rest_mass_actual_native_spacetime_tensor_smooth_of_actual_tensor C.invFun B BC U U.isOpen C.inv_smooth i j).continuousOn
  have g:=kn_actual_equal_latitude_pull_of_two_continuous_true_native_fields_identifies_them_everywhere P
    (restMassActualNativeSpacetimeTensorPull C.invFun H.g) (knActualCompactWrittenMetric P) (orig H.g H.g_smooth)
    (fun i j=>(kn_actual_cartesian_original_g_and_F_coefficients_smooth_every_axis P q b i j).1.continuousOn)
    (fun x=>(polar x).1.trans (kn_actual_dimensionful_cartesian_metric_and_signed_Maxwell_pencil_have_exact_latitude_coordinate_pulls P q b x).2.2.1.symm)
  have f:=kn_actual_equal_latitude_pull_of_two_continuous_true_native_fields_identifies_them_everywhere P
    (restMassActualNativeSpacetimeTensorPull C.invFun H.F) (knActualCartesianWrittenFaraday P q b) (orig H.F H.F_smooth)
    (fun i j=>(kn_actual_cartesian_original_g_and_F_coefficients_smooth_every_axis P q b i j).2.continuousOn)
    (fun x=>(polar x).2.trans (kn_actual_dimensionful_cartesian_metric_and_signed_Maxwell_pencil_have_exact_latitude_coordinate_pulls P q b x).2.2.2.symm)
  apply kn_actual_a_true_inverse_rest_chart_and_the_tensors_are_sufficient_for_the_public_KN_match H p α θ mag norm C
  intro z
  let x:=C.invFun z.val
  let J:=mfderiv STModel STModel C.toFun x
  let K:=mfderiv STModel STModel C.invFun z.val
  have hx:x∈H.outside:=C.mapsInv z.property
  have eq:C.toFun x=z.val:=C.right_inv z.property
  have l:= (actual_marked_open_chartDiffeo_both_same_derivative_inverses H.outside U H.actualOutside_isOpen U.isOpen C x hx).1
  change LeftInverse (mfderiv STModel STModel C.invFun (C.toFun x)) J at l
  rw [eq] at l
  constructor
  · exact (congrArg K (gen x hx).symm).trans (l _)
  · intro u v
    have a:=kn_actual_native_exterior_matrix_pull_evaluates_the_same_original_tensor_on_every_vector C.invFun H.g z.val u v
    have d:=kn_actual_native_exterior_matrix_pull_evaluates_the_same_original_tensor_on_every_vector C.invFun H.F z.val u v
    constructor
    · rw [chartB_eval] at a ⊢
      rw [g z] at a
      exact a.symm
    · rw [chartB_eval] at d ⊢
      rw [f z] at d
      exact d.symm

end
end EMClassification.KNParameters
#print axioms EMClassification.KNParameters.kn_actual_nonpolar_round_inverse_of_the_original_metric_and_original_Maxwell_field_gives_global_published_matching
