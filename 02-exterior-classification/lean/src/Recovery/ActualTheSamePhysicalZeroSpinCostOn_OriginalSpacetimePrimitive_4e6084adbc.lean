import integration_tod3.RecoveryActualTheGenuineStaticGaugeMeasuresItsThreePhysicalCurvatureRowsBeforeAnyPrimitiveExists
import integration_tod3.RecoveryActualPositiveStaticCostIsMeasuredOnTheTwoOriginalNativeFieldsWithoutAnySlotRegistration

namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 RestHarmonic SpinClifford SpinEnd StationaryRotation StationaryRicci ChartCovariance StationaryTransform StationaryPrimitive PairedGeometry SwitchedFlux EMClassification.PairedFlux KNConverse
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3700000

def actualRecoveryNativeSpatialFrameBlock (J:FourMatrix) : Matrix Ix3 Ix3 ℝ:=
  J.submatrix Fin.succ Fin.succ

def actualRecoveryNativeCurvatureInTrueFrame (B:Matrix Ix3 Ix3 ℝ) (J:FourMatrix) : V3 :=
  let L:=actualRecoveryNativeSpatialFrameBlock J
  horizontalCurvatureDensityRead 1 (L.transpose*B*L)

def actualRecoveryNativeMeasuredPositiveStaticBook (G F₁ F₂:Cov2) (Ω₀:SpaceTimeModel→Matrix Ix3 Ix3 ℝ) (sg:ℝ) (x:SpaceTimeModel) : Prop :=
  let N:=restMassTrueGraphLapse G x
  let n:=restMassTrueGraphNormal G x
  ∀J:FourMatrix,ηLorentzFour=J.transpose*G x*J → 0<sg*J.det → J *ᵥ frameUnit 0=n.ofLp →
    let c:=actualRecoveryNativeCurvatureInTrueFrame (Ω₀ x) J
    let e:=actualPairElectricWritten F₁ x J
    let b:=actualPairMagneticWritten G F₁ x J sg
    let B:=actualPairMagneticWritten G F₂ x J sg
    ∃K:M3,matrixSq K+sq3 e+sq3 b+sq3 c=0 ∧ B+b=(N+1/2) • c

theorem actual_recovery_a_genuine_adapted_frame_restricts_to_an_invertible_spatial_coframe
    (J:FourMatrix) (sg:ℝ) (ori:0<sg*J.det) (horizontal:∀i:Ix3,J 0 i.succ=0) :
    IsUnit (actualRecoveryNativeSpatialFrameBlock J).det := by
  have det:J.det=J 0 0*(actualRecoveryNativeSpatialFrameBlock J).det:=by
    rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ]
    simp [horizontal,actualRecoveryNativeSpatialFrameBlock,Fin.succAbove_zero]
  apply isUnit_iff_ne_zero.mpr
  intro h
  rw [det,h,mul_zero,mul_zero] at ori
  exact (lt_irrefl 0) ori

theorem actual_recovery_the_true_native_positive_spin_cost_forces_the_entire_original_primitive
    (Ω:Set SpaceTimeModel) (g:Cov2) (Er Φ:SpaceTimeModel→ℂ) (F B:SpaceTimeModel→Two)
    (R:ActualOriginalRotationChart Ω g Er Φ F B) (safe:∀x∈Ω,0<1+g x 0 0) (sg:ℝ) (sign:sg=1 ∨ sg= -1) :
    let t:=Real.pi/2
    let U:=originalU Er
    let D:=registeredAngleD U t
    let w:=actualRecoveryNativeGaugeFromOldMetric g D
    let W:=fun _:ℝ=>w
    let G:=registeredAngleMetric g U W t
    let F₁:=readRealTwo (registeredAngleFirst U Φ F B W t)
    let F₂:=readRealTwo (registeredAngleSecond U B W t)
    let Ω₀:=actualRecoveryPrescribedNativeSpatialCurvature w U B
    (∀x∈Ω,MetricConnectionAt G x) →
    (∀x∈Ω,∀a:Ix3→ℝ,a≠0→0<spinPhysicalQuadratic (restMassPhysicalSpatialBlock G x) a) →
    (∀x∈Ω,actualRecoveryNativeMeasuredPositiveStaticBook G F₁ F₂ Ω₀ sg x) →
    (∀i,ContDiffOn ℝ ∞ (fun x=>w x i) Ω) ∧ (∀x,w x 0=1-D x) ∧
      ∀x∈Ω,dOne (dChartOne (fun v=>realToComplexSlot (w v)) x)=registeredPrimitiveTheta U B 0 x := by
  intro t U D w W G F₁ F₂ Ω₀ conn pos cost
  apply actual_recovery_all_native_curl_rows_follow_from_the_genuine_curvature_vector_in_any_moving_spatial_frame Ω g Er Φ F B R safe
  intro x hx
  have nz:U x≠0:=actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator Ω g Er Φ F B R x hx (safe x hx)
  have dn:D x≠0:=by change Complex.normSq (chiAngle (U x) (Real.pi/2))≠0;rw [kn_sZero_actual_angle_uses_U];exact (Complex.normSq_pos.mpr nz).ne'
  have time:(∑j:Ix4,stationTime j*w x j)=1-D x:=by simp [stationTime,w,actualRecoveryNativeGaugeFromOldMetric]
  have lor:(G x).det<0:=by
    change (actualRankMetric (g x) stationTime (w x) (D x)).det<0
    rw [actual_rank_metric_det _ _ _ _ dn time]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero dn) (R.gNeg x hx)
  obtain ⟨_,J,jo,jg,_,jH,jn⟩:=actual_recovery_same_spacelike_section_has_original_oriented_normal_frame G x (conn x hx) lor
    (actual_registered_metric_symmetry g U W R.gSymm t x) (pos x hx) sg sign
  refine ⟨actualRecoveryNativeSpatialFrameBlock J,actual_recovery_a_genuine_adapted_frame_restricts_to_an_invertible_spatial_coframe J sg jo jH,?_⟩
  obtain ⟨K,price,_⟩:=cost x hx J jg jo jn
  let c:=actualRecoveryNativeCurvatureInTrueFrame (Ω₀ x) J
  change c=0
  apply (norm_sq3_zero c).mp
  have k:=matrixSq_nonneg K
  have e:=norm_sq3_nonneg (actualPairElectricWritten F₁ x J)
  have b:=norm_sq3_nonneg (actualPairMagneticWritten G F₁ x J sg)
  have v:=norm_sq3_nonneg c
  change matrixSq K+sq3 (actualPairElectricWritten F₁ x J)+sq3 (actualPairMagneticWritten G F₁ x J sg)+sq3 c=0 at price
  linarith only [k,e,b,v,price]

#print axioms actual_recovery_a_genuine_adapted_frame_restricts_to_an_invertible_spatial_coframe
#print axioms actual_recovery_the_true_native_positive_spin_cost_forces_the_entire_original_primitive
end
end EMClassification.Tod3.Recovery