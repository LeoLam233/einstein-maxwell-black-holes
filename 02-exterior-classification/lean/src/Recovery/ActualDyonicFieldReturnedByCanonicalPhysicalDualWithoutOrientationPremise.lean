import integration_tod3.RecoveryActualTwoRealHodgeChoicesDifferByOneGlobalSignEvenAtZeros
import integration_tod3.RecoveryActualOriginalStaticFieldsGivePublishedC30RMatchInNativeChart
import TOD2_FORWARD_MP_ACTUAL_ONE_ROTATED_HODGE_FOR_EVERY_MATCHED_ORIGINAL_DOC_M11

/-! The pure electric inverse, its true physical Hodge companion and
the original one-angle Maxwell rotation restore the published dyonic
model. The time/space chart need not be declared positively oriented:
a single sign, chosen on the connected original DOC and valid also
at every zero of E, is absorbed into the global angle. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Topology Tod4 RestHarmonic MPCenters ConverseGlue ChartCovariance
open scoped Topology ContDiff Manifold BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3300000

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem actual_recovery_native_matrix_read_on_all_two_tangent_legs (G:Cov2) (z a b:SpaceTimeModel) :
    matrixBilinear (G z) a b=chartB G z a b := by
  rw [chartB_eval]
  simp only [matrixBilinear,mul_assoc]

theorem actual_recovery_original_pure_electric_metric_and_any_true_dual_restore_one_dyonic_angle
    (H:ClassificationInput (M:=M) (S:=S)) {k:ℕ} (P:MPCenters k) (α θ:ℝ) (C:ChartDiffeo H.outside (MPregion P))
    (norm:NormalizesAtEnd H α) (line:∀x∈H.outside,∀t,C.toFun (H.flow.eval t x)=C.toFun x+(t/α) • eAxis 0)
    (E B:MetricField M) (Bstar:ActualDualOn H.outside H.g E B)
    (real:∀x∈H.outside,∀a b:TVec x,H.F x a b=Real.cos θ*E x a b+Real.sin θ*B x a b)
    (pure:∀x∈H.outside,∀a b:TVec x,let z:=C.toFun x;let J:TVec x→L[ℝ]SpaceTimeModel:=mfderiv STModel STModel C.toFun x
      H.g x a b=matrixBilinear (MPmatrix P false z) (J a) (J b) ∧ E x a b=matrixBilinear (MPmatrix P true z) (J a) (J b)) :
    ∃φ:ℝ,(φ=θ ∨ φ= -θ) ∧ MatchesMPInAt H P α φ C := by
  classical
  let G:=MPmatrix P false
  let A:=MPmatrix P true
  let W:=originalNativeCartesianAmbientDual C.toFun G A
  have O:IsOpen (MPregion P):=by rw [mp_actual_published_region_is_same_native_Cartesian_exterior P];exact P.actualMPExteriorOpen.isOpen
  have den (x:M) (hx:x∈H.outside) : (G (C.toFun x)).det<0 := by
    let z:=C.toFun x
    let X:P.actualMPExteriorOpen:=⟨z,by change z∈(P.actualMPExteriorOpen:Set SpaceTimeModel);rw [←P.mp_actual_published_region_is_same_native_Cartesian_exterior];exact C.mapsTo hx⟩
    have g:= (P.mp_actual_published_Cartesian_both_tensors_are_the_same_exact_native_tensors X).1
    change G z=P.actualMPFullNativeMetric z at g
    change (G z).det<0
    rw [g]
    let U:=P.actualMPFullNativeH z
    have pos:0<U:=P.actualMPAmbientH_pos _
    have t:(mpStaticNativeMetric U).det= -(U^2)^2:=by
      simp [mpStaticNativeMetric,Matrix.det_diagonal,Fin.prod_univ_succ]
      field_simp [pos.ne']
    change (mpStaticNativeMetric U).det<0
    rw [t];exact neg_lt_zero.mpr (sq_pos_of_pos (sq_pos_of_pos pos))
  have pureG (x:M) (hx:x∈H.outside) (i j:TVec x) :
      let J:TVec x→L[ℝ]SpaceTimeModel:=mfderiv STModel STModel C.toFun x
      H.g x i j=chartB G (C.toFun x) (J i) (J j) := by
    intro J
    exact ((pure x hx i j).1).trans (actual_recovery_native_matrix_read_on_all_two_tangent_legs G _ _ _)
  have pureE (x:M) (hx:x∈H.outside) (i j:TVec x) :
      let J:TVec x→L[ℝ]SpaceTimeModel:=mfderiv STModel STModel C.toFun x
      E x i j=chartB A (C.toFun x) (J i) (J j) := by
    intro J
    exact ((pure x hx i j).2).trans (actual_recovery_native_matrix_read_on_all_two_tangent_legs A _ _ _)
  have wstar : ActualDualOn H.outside H.g E W :=
    original_same_native_cartesian_pullback_recognizes_true_ambient_dual H.outside H.actualOutside_isOpen C.toFun C.smooth
      (fun x hx=>(actual_marked_open_chartDiffeo_both_same_derivative_inverses H.outside (MPregion P) H.actualOutside_isOpen O C x hx).2.2)
      H.g E H.lorentz G A den pureG pureE
  let _ : SimplyConnectedSpace H.outside:=H.actualOutside_simplyConnected
  let b:H.outside:=Classical.arbitrary H.outside
  have dc:IsPreconnected H.outside:=isPreconnected_iff_preconnectedSpace.mpr inferInstance
  obtain ⟨s,hs,comp⟩:=actual_recovery_any_two_duals_of_same_physical_field_differ_only_by_one_global_sign H.outside
    H.actualOutside_isOpen dc b.val b.property H.g E W B wstar Bstar
  have Wq (x:M) (i j:TVec x) :
      let J:TVec x→L[ℝ]SpaceTimeModel:=mfderiv STModel STModel C.toFun x
      W x i j=matrixBilinear (hodgeTwo G A (C.toFun x)) (J i) (J j) := by
    intro J
    rw [show W x i j=chartB (fun z=>physicalPointDual (G z) (A z) 1) (C.toFun x) (J i) (J j) from
      original_native_cartesian_ambient_dual_pair C.toFun G A x i j,chartB_eval]
    simp only [physicalPointDual_eq_coord,one_mul,matrixBilinear,mul_assoc]
  have combine (φ:ℝ) (co:Real.cos φ=Real.cos θ) (si:Real.sin φ=Real.sin θ*s) :
      MatchesMPInAt H P α φ C := by
    refine ⟨norm,?_⟩
    intro x hx
    refine ⟨actual_recovery_smooth_constructed_stationary_chart_sends_true_generator H C α norm.1 line x hx,
      fun i j=>(pure x hx i j).1,?_⟩
    intro i j
    let J:TVec x→L[ℝ]SpaceTimeModel:=mfderiv STModel STModel C.toFun x
    let z:=C.toFun x
    change H.F x i j=Real.cos φ*matrixBilinear (A z) (J i) (J j)+Real.sin φ*matrixBilinear (hodgeTwo G A z) (J i) (J j)
    rw [real x hx i j,(pure x hx i j).2,comp x hx i j,Wq,co,si,mul_assoc]
  rcases hs with hx|hx
  · exact ⟨θ,Or.inl rfl,combine θ rfl (by rw [hx,mul_one])⟩
  · exact ⟨-θ,Or.inr rfl,combine (-θ) (Real.cos_neg _) (by rw [Real.sin_neg,hx,mul_neg_one])⟩

#print axioms actual_recovery_native_matrix_read_on_all_two_tangent_legs
#print axioms actual_recovery_original_pure_electric_metric_and_any_true_dual_restore_one_dyonic_angle
end
end EMClassification.Tod3.Recovery