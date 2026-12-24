import C30RTod6EachActualOrdinaryAndMixedPositiveReceiverProducesItsOwnOriginalErnstAndBoostDataAndTheOpenRealParameterDomainOfItsGenuineNormalizedMetric
import C30RSeatEndsTheGenuineTwoUnequalRatioRindlerWriterHasBothOfItsExactNormalJacobianColumnsAndItsOriginalAngularColumnsThroughEveryActualRescaledTimeR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Metric Matrix ContinuousLinearMap ClassificationInput Tod4 WedgeEdge TopologicalSpace Tod3.ChartCovariance Tod3.RestHarmonic Tod3.SpinClifford Tod3.StationaryRicci Tod3.Recovery
open scoped Topology BigOperators ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "E"=>SpaceTimeModel
local notation "Ω"=>(ℝ×ℝ)
local notation "PC"=>𝓘(ℝ,Ω)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold CutModel ∞ S]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

private theorem tod6DetFromTheActualRegularPullAtTheSingleEvent
 (G:Cov2)(z:E)(I:E≃L[ℝ]E)(read:∀a b,chartB G z a b=graphMinkowskiPair (I a) (I b)):
 (G z).det<0:=by
 let δ(i:Ix4):ℝ:=if i=0 then -1 else 1
 let B:Cov2:=fun _=>Matrix.diagonal δ
 have neg:(B z).det<0:=by
   change (Matrix.diagonal δ).det<0
   rw [Matrix.det_diagonal,Fin.prod_univ_succ]
   simp [δ]
 have eq:G z=(fluxTransferMatrix I.toContinuousLinearMap).transpose*B z*fluxTransferMatrix I.toContinuousLinearMap:=by
   ext i j
   rw [fluxTransferMatrix_pair,←chartB_axes G z i j,read,chartB_eval]
   simp only [B,Matrix.diagonal_apply,ite_mul,zero_mul]
   change -(I (eAxis i) 0*I (eAxis j) 0)+(∑l:Ix3,I (eAxis i) l.succ*I (eAxis j) l.succ)=_
   simp [δ,Fin.sum_univ_succ]
 rw [eq]
 apply lorentzMetric_det_negative _ _ neg
 rw [fluxTransferMatrix_det]
 exact I.toLinearEquiv.isUnit_det'.ne_zero



private theorem tod6OriginalSpaceTimeRegularDerivativeMakesItsOwnGenuineNegativeMetricDensity
 (X:E→M)(z:E)(reg:PhysicalRegularAt X z):
 ((restMassActualNativeSpacetimeTensorPull X H.g) z).det<0:=by
 obtain ⟨A,ar⟩:=H.lorentz (X z)
 let D:=mfderiv NativeSpaceTimeModel STModel X z
 let J:E→L[ℝ]E:=A.toContinuousLinearMap.comp D
 have ij:Injective J:=A.injective.comp reg.2
 let I:E≃L[ℝ]E:=(LinearEquiv.ofBijective J.toLinearMap ⟨ij,LinearMap.injective_iff_surjective.mp ij⟩).toContinuousLinearEquiv
 apply tod6DetFromTheActualRegularPullAtTheSingleEvent (restMassActualNativeSpacetimeTensorPull X H.g) z I
 intro a b
 exact (actual_recovery_original_native_tensor_pull_reads_all_physical_tangent_pairings H.g X z a b).trans (ar (D a) (D b))

/-- The rate-changing two-axis map uses its real parameter and positive inverse radius.
The equal and opposite boost terms determine time; their sum determines radius. -/
theorem c30rTod6_at_every_actual_positive_radius_the_true_two_normal_ratio_flight_has_four_independent_Jacobian_columns
 (μ ν κ:ℝ)(mp:0<μ)(np:0<ν)(kp:0<κ)(z:E)(rad:0<z 1):
 IsUnit (normalizedRindlerShapeJacobian (actualTwoRatioRindlerShape μ ν κ) z).det:=by
 let D:=fderiv ℝ (actualTwoRatioRindlerShape μ ν κ) z
 have ker(v:E)(zero:D v=0):v=0:=by
  have eq:=(the_actual_two_ratio_rindler_blowup_writes_its_exact_four_Jacobian_columns_at_every_clock_value μ ν κ z v).symm.trans zero
  have ab:∀i:Ix4,((μ*Real.exp (κ*z 0)*(v 1+κ*z 1*v 0)) • eAxis 0+(ν*Real.exp (-(κ*z 0))*(v 1-κ*z 1*v 0)) • eAxis 1+c30rTod5LiftArmScreen (v 2,v 3)) i=(0:E) i:=
    fun i=>congrArg (fun p:E=>p i) eq
  have h0:μ*Real.exp (κ*z 0)*(v 1+κ*z 1*v 0)=0:=by simpa [c30rTod5LiftArmScreen,eAxis] using ab 0
  have h1:ν*Real.exp (-(κ*z 0))*(v 1-κ*z 1*v 0)=0:=by simpa [c30rTod5LiftArmScreen,eAxis] using ab 1
  have h2:v 2=0:=by simpa [c30rTod5LiftArmScreen,eAxis] using ab 2
  have h3:v 3=0:=by simpa [c30rTod5LiftArmScreen,eAxis] using ab 3
  have add: v 1+κ*z 1*v 0=0:=(mul_eq_zero.mp h0).resolve_left (mul_ne_zero mp.ne' (Real.exp_ne_zero _))
  have sub: v 1-κ*z 1*v 0=0:=(mul_eq_zero.mp h1).resolve_left (mul_ne_zero np.ne' (Real.exp_ne_zero _))
  have vr:v 1=0:=by linarith only [add,sub]
  have prod:κ*z 1*v 0=0:=by linarith only [add,sub]
  have vt:v 0=0:=(mul_eq_zero.mp prod).resolve_left (mul_ne_zero kp.ne' rad.ne')
  ext i
  fin_cases i
  · exact vt
  · exact vr
  · exact h2
  · exact h3
 have inj:Injective D:=by
  intro a b eq;apply sub_eq_zero.mp;apply ker;rw [map_sub,eq,sub_self]
 let I:E≃L[ℝ]E:=(LinearEquiv.ofBijective D.toLinearMap ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩).toContinuousLinearEquiv
 have eqJ:normalizedRindlerShapeJacobian (actualTwoRatioRindlerShape μ ν κ) z=fluxTransferMatrix I.toContinuousLinearMap:=by
   ext i j
   rw [fluxTransferMatrix_apply]
   rfl
 rw [eqJ,fluxTransferMatrix_det]
 exact I.toLinearEquiv.isUnit_det'

/-- No external norm, coframe, determinant, or undeformed immersion hypothesis
survives: on the positive part of the actual old writer the field, its normalized
densities and its real parameter extension all come from the original exterior. -/
theorem c30rTod6_the_true_positive_physical_end_on_its_actual_open_quadrant_produces_its_joint_parameter_room_with_full_Lorentz_frames_and_negative_determinants_without_any_separate_baseline_matrix_test
 (Qe:ActualNormalizedErnstPotentials H)(X:E→M)(g:Cov2)(O:Opens E)(own:C30RTod6TruePositiveErnstAndVelocityRoom Qe X g O)
 (μ ν κ ε:ℝ)(mp:0<μ)(np:0<ν)(kp:0<κ)(ep:0<ε)(y:Ω)(Z:Opens E):
 let ψ:=actualTwoRatioRindlerShape μ ν κ
 let f:=fun z:E=>c30rTod5LiftArmScreen y+ε • ψ z
 let G:=fun s=>c30rTod6OriginalPhysicalPositiveZoom X (c30rGlobalSharpTensor Qe s) μ ν κ ε y
 MapsTo f Z (c30rTod6GenuineTwoOpenPositiveAxes O)→
 ∃W:Opens (ℝ×E), (Icc (0:ℝ) 1)×ˢ(Z:Set E)⊆W ∧ (W:Set (ℝ×E))⊆(univ:Set ℝ)×ˢ(Z:Set E) ∧
 (∀i j:Ix4,ContDiffOn ℝ ∞ (fun t:ℝ×E=>G t.1 t.2 i j) W) ∧
 ∀t∈W,(G t.1 t.2).det<0 ∧ (G t.1 t.2).transpose=G t.1 t.2 ∧
  ∃L:E≃L[ℝ]E,∀u v,chartB (G t.1) t.2 u v=graphMinkowskiPair (L u) (L v):=by
 intro ψ f G maps
 apply c30rTod6_the_same_ordinary_or_mixed_true_quadrant_produces_its_open_deformed_parameter_chamber_without_any_externally_supplied_Ernst_functions_or_smooth_velocity Qe X g O own μ ν κ ε y Z maps
 intro z hz
 have rz:0<z 1:=by
   have h:0<ε*(μ*(axisRead 1 z)*Real.exp (κ*axisRead 0 z)):=by
     simpa [f,ψ,c30rTod5LiftArmScreen,actualTwoRatioRindlerShape,eAxis] using (maps hz).2.1
   exact (mul_pos_iff_of_pos_left mp).mp ((mul_pos_iff_of_pos_right (Real.exp_pos _)).mp ((mul_pos_iff_of_pos_left ep).mp h))
 have reg:PhysicalRegularAt X (f z):=(own.choose_spec.1 (f z) (maps hz)).1
 let raw:=restMassActualNativeSpacetimeTensorPull X H.g
 let P:=normalizedRindlerShapeJacobian ψ z
 have dRaw:(raw (f z)).det<0:=tod6OriginalSpaceTimeRegularDerivativeMakesItsOwnGenuineNegativeMetricDensity X (f z) reg
 have dP:IsUnit P.det:=c30rTod6_at_every_actual_positive_radius_the_true_two_normal_ratio_flight_has_four_independent_Jacobian_columns μ ν κ mp np kp z rz
 have paid:(P.transpose*raw (f z)*P).det<0:=lorentzMetric_det_negative (raw (f z)) P dRaw dP.ne_zero
 have metric:G 1 z=P.transpose*raw (f z)*P:=by
   change c30rTod6OriginalPhysicalPositiveZoom X (c30rGlobalSharpTensor Qe 1) μ ν κ ε y z=_
   rw [c30rSharpIdentityAtOriginalParameter]
   exact the_original_two_normal_writer_after_angular_blowup_has_exactly_the_rescaled_signed_metric_with_both_derivative_columns_and_no_remaining_inverse_radius raw ψ (c30rTod5LiftArmScreen y) z ε ep.ne' ((both_material_normal_ratios_and_the_genuine_receiving_angle_are_smooth_in_the_same_rescaled_rindler_room μ ν κ).1.contDiffAt.differentiableAt (by simp))
 change IsUnit (G 1 z).det
 rw [metric]
 exact isUnit_iff_ne_zero.mpr paid.ne
/-- In particular the undeformed numerical Jacobian required by the native compact exhaustion
is already paid in this very same measured positive chart. -/
theorem c30rTod6_the_normalized_undeformed_matrix_already_has_its_own_nonzero_density_for_every_true_positive_end_sample
 (Qe:ActualNormalizedErnstPotentials H)(X:E→M)(g:Cov2)(O:Opens E)(own:C30RTod6TruePositiveErnstAndVelocityRoom Qe X g O)
 (μ ν κ ε:ℝ)(mp:0<μ)(np:0<ν)(kp:0<κ)(ep:0<ε)(y:Ω)(Z:Opens E)
 (maps:MapsTo (fun z:E=>c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ ν κ z) Z (c30rTod6GenuineTwoOpenPositiveAxes O)):
 ∀z∈Z,IsUnit ((c30rTod6OriginalPhysicalPositiveZoom X (c30rGlobalSharpTensor Qe 1) μ ν κ ε y) z).det:=by
 obtain ⟨W,inside,_,_,det⟩:=c30rTod6_the_true_positive_physical_end_on_its_actual_open_quadrant_produces_its_joint_parameter_room_with_full_Lorentz_frames_and_negative_determinants_without_any_separate_baseline_matrix_test Qe X g O own μ ν κ ε mp np kp ep y Z maps
 intro z hz
 exact isUnit_iff_ne_zero.mpr (det (1,z) (inside ⟨⟨zero_le_one,le_rfl⟩,hz⟩)).1.ne
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_normalized_undeformed_matrix_already_has_its_own_nonzero_density_for_every_true_positive_end_sample
#print axioms EMClassification.C30RSeatEnds.c30rTod6_at_every_actual_positive_radius_the_true_two_normal_ratio_flight_has_four_independent_Jacobian_columns
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_true_positive_physical_end_on_its_actual_open_quadrant_produces_its_joint_parameter_room_with_full_Lorentz_frames_and_negative_determinants_without_any_separate_baseline_matrix_test
