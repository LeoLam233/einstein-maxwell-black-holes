import integration_tod3.RecoveryActualZeroHorizontalCurvatureDeterminesTheFullNativeCanonicalPrimitiveCurlFromTheOriginalErnstFields
import integration_tod3.RecoveryActualTheStaticScalarGermAndItsPhaseAreReadFromTheOriginalSecondErnstPotential

/-! This is the actual horizontal two-form in the s=0 section.
It is computable even before a genuine spacetime primitive exists.
Its three components, on any nonsingular spatial coframe, test all
of dw-Theta. Positivity of q_0 gives U != 0 from the original Ernst
constraint itself. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 SpinClifford StationaryRotation StationaryRicci ChartCovariance StationaryTransform StationaryPrimitive PairedGeometry
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3700000

def actualRecoveryPrescribedNativeSpatialCurvature (w:SpaceTimeModel→V4) (U:SpaceTimeModel→ℂ)
    (B:SpaceTimeModel→Two) (y:SpaceTimeModel) : Matrix Ix3 Ix3 ℝ :=
  fun i j=>realExteriorChart w y i.succ j.succ-(registeredPrimitiveTheta U B 0 y i.succ j.succ).re

theorem actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator
    (Ω:Set SpaceTimeModel) (g:Cov2) (Er Φ:SpaceTimeModel→ℂ) (F B:SpaceTimeModel→Two)
    (R:ActualOriginalRotationChart Ω g Er Φ F B) (y:SpaceTimeModel) (hy:y∈Ω) (q₀:0<1+g y 0 0) : originalU Er y≠0 := by
  intro h
  have gg:stationaryNorm (g y) stationTime= -(g y 0 0):=by simp [stationaryNorm,dotProduct,stationTime,actual_recovery_stationary_time_flat_reads_zero_row]
  have f:=R.fErnst y hy
  rw [gg,h,Complex.zero_re] at f
  linarith [Complex.normSq_nonneg (Φ y)]

theorem actual_recovery_the_native_prescribed_spatial_curvature_is_skew
    (Ω:Set SpaceTimeModel) (g:Cov2) (Er Φ:SpaceTimeModel→ℂ) (F B:SpaceTimeModel→Two)
    (R:ActualOriginalRotationChart Ω g Er Φ F B) (w:SpaceTimeModel→V4) (y:SpaceTimeModel) (hy:y∈Ω) :
    ∀i j:Ix3,actualRecoveryPrescribedNativeSpatialCurvature w (originalU Er) B y i j=
      -actualRecoveryPrescribedNativeSpatialCurvature w (originalU Er) B y j i := by
  obtain ⟨J,ji,jg⟩:=R.ernst.frame y hy
  have TH:=actual_fixed_chart_theta_from_Ernst g Er B 0 y J ji jg
    (((R.ernst.ernstSmooth y hy).contDiffAt (R.ernst.isOpen.mem_nhds hy)).differentiableAt (by simp))
    (fun a b=>((R.ernst.Hsmooth a b y hy).contDiffAt (R.ernst.isOpen.mem_nhds hy)).differentiableAt (by simp))
    (R.ernst.Hskew y hy) (R.ernst.Hdual y hy) (R.ernst.Hclosed y hy) (R.ernst.Hcontract y hy)
  intro i j
  have e:(registeredPrimitiveTheta (originalU Er) B 0 y i.succ j.succ).re= -(registeredPrimitiveTheta (originalU Er) B 0 y j.succ i.succ).re:=TH.1 i.succ j.succ
  unfold actualRecoveryPrescribedNativeSpatialCurvature realExteriorChart
  linarith only [e]

theorem actual_recovery_curvature_measured_in_any_invertible_real_spatial_frame_has_no_missing_components
    (B L:Matrix Ix3 Ix3 ℝ) (is:IsUnit L.det) (sk:∀i j,B i j= -B j i)
    (zero:horizontalCurvatureDensityRead 1 (L.transpose*B*L)=0) : B=0 := by
  have inv':L*L⁻¹=1:=Matrix.mul_nonsing_inv L is
  have bt:B.transpose= -B:=by ext i j;exact sk j i
  have skew:(L.transpose*B*L).transpose= -(L.transpose*B*L):=by
    simp only [Matrix.transpose_mul,Matrix.transpose_transpose,bt,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc]
  have z:(L.transpose*B*L:Matrix Ix3 Ix3 ℝ)=(0:Matrix Ix3 Ix3 ℝ):=actual_horizontal_true_curvature_matrix_zero_from_same_c 1 one_ne_zero (L.transpose*B*L)
    (fun i j=>congrArg (fun M:Matrix Ix3 Ix3 ℝ=>M j i) skew) _ rfl zero
  calc
    B=1*B*1:=by simp
    _=(L*L⁻¹).transpose*B*(L*L⁻¹):=by rw [inv',Matrix.transpose_one]
    _=(L⁻¹).transpose*(L.transpose*B*L)*L⁻¹:=by rw [Matrix.transpose_mul];noncomm_ring
    _=0:=by rw [z,Matrix.mul_zero,Matrix.zero_mul]

theorem actual_recovery_all_native_curl_rows_follow_from_the_genuine_curvature_vector_in_any_moving_spatial_frame
    (Ω:Set SpaceTimeModel) (g:Cov2) (Er Φ:SpaceTimeModel→ℂ) (F B:SpaceTimeModel→Two)
    (R:ActualOriginalRotationChart Ω g Er Φ F B) (safe:∀x∈Ω,0<1+g x 0 0) :
    let U:=originalU Er
    let D:=registeredAngleD U (Real.pi/2)
    let w:=actualRecoveryNativeGaugeFromOldMetric g D
    let Ω₀:=actualRecoveryPrescribedNativeSpatialCurvature w U B
    (∀x∈Ω,∃L:Matrix Ix3 Ix3 ℝ,IsUnit L.det ∧ horizontalCurvatureDensityRead 1 (L.transpose*Ω₀ x*L)=0) →
      (∀i,ContDiffOn ℝ ∞ (fun x=>w x i) Ω) ∧ (∀x,w x 0=1-D x) ∧
        ∀x∈Ω,dOne (dChartOne (fun v=>realToComplexSlot (w v)) x)=registeredPrimitiveTheta U B 0 x := by
  intro U D w Ω₀ dz
  obtain ⟨sm,tm,read⟩:=actual_recovery_original_Ernst_time_rows_and_the_three_spatial_curls_determine_the_entire_prescribed_primitive Ω g Er Φ F B R (fun x hx=>(safe x hx).ne')
  refine ⟨sm,tm,read ?_⟩
  intro x hx i j
  obtain ⟨L,li,cz⟩:=dz x hx
  have z:=actual_recovery_curvature_measured_in_any_invertible_real_spatial_frame_has_no_missing_components (Ω₀ x) L li
    (actual_recovery_the_native_prescribed_spatial_curvature_is_skew Ω g Er Φ F B R w x hx) cz
  exact sub_eq_zero.mp (congrArg (fun M:M3=>M i j) z)

#print axioms actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator
#print axioms actual_recovery_curvature_measured_in_any_invertible_real_spatial_frame_has_no_missing_components
#print axioms actual_recovery_all_native_curl_rows_follow_from_the_genuine_curvature_vector_in_any_moving_spatial_frame
end
end EMClassification.Tod3.Recovery