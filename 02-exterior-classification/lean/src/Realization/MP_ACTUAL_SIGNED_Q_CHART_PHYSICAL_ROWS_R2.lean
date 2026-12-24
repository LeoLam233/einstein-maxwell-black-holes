import TOD2_REALIZATION_MP_ACTUAL_SIGNED_WHOLE_FARADAY_PULL_R5
import TOD2_REALIZATION_KN_ACTUAL_Q_NATIVE_METRIC_SLOT_IDENTITY_R3
import TOD2_REALIZATION_KN_ACTUAL_SIGNED_QCHART_ANALYTIC_R4

/-! Exact four physical nonpolar rows on the same signed MP
collar. The angular metric is read from the actual sphere legs
and has its own true determinant across the original puncture. -/
namespace EMClassification.MPCenters
open Set Function Matrix KNConverse
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
local notation "E" => SpaceTimeModel
local notation "V" => KNModelVelocity
variable {k:ℕ}

def mpActualSignedQPoint (z:E) : ℝ×Spatial :=
  (axisRead 1 z,knActualPositiveLatSphere (axisRead 2 z) (axisRead 3 z))

def mpActualSignedQColumn (z u:E) : V :=
  ((axisRead 0 u,axisRead 1 u),
    knActualPositiveLatVelocity (axisRead 2 z) (axisRead 3 z) (axisRead 2 u) (axisRead 3 u))

def mpActualSignedQMetric (P:MPCenters k) (i:Fin k) (ε:ℝ) : Cov2 := fun z=>
  let U:=mpActualSignedQPoint z
  let A:=P.mpSignedCollarMetricAngular i U
  let C:=P.mpSignedCollarMetricCross i ε U
  let S:=1-(axisRead 2 z)^2
  !![P.mpSignedCollarMetricTime i U,C,0,0;C,P.mpSignedCollarMetricRadial i U,0,0;
      0,0,A/S,0;0,0,0,A*S]

def mpActualSignedQFaraday (P:MPCenters k) (i:Fin k) (ε:ℝ) : Cov2 := fun z a b=>
  P.mpActualSignedNativeFaraday i ε (mpActualSignedQPoint z)
    (mpActualSignedQColumn z (eAxis a)) (mpActualSignedQColumn z (eAxis b))

theorem mp_actual_signed_Q_metric_reads_same_native_tangent_rows
    (P:MPCenters k) (i:Fin k) (ε:ℝ) (z:E) (a b:Ix4) (Q:axisRead 2 z∈Ioo (-1:ℝ) 1) :
    P.mpActualSignedNativeMetric i ε (mpActualSignedQPoint z)
      (mpActualSignedQColumn z (eAxis a)) (mpActualSignedQColumn z (eAxis b))=
      P.mpActualSignedQMetric i ε z a b := by
  let S:=1-(axisRead 2 z)^2
  have D : spatialDot (mpActualSignedQColumn z (eAxis a)).2 (mpActualSignedQColumn z (eAxis b)).2 =
      axisRead 2 (eAxis a)*axisRead 2 (eAxis b)/S+S*axisRead 3 (eAxis a)*axisRead 3 (eAxis b) := by
    unfold spatialDot
    rw [Fin.sum_univ_three]
    exact (kn_native_Q_sphere_legs_read_exact_azimuth_and_spatial_pair (axisRead 2 z) (axisRead 3 z)
      (axisRead 2 (eAxis a)) (axisRead 2 (eAxis b)) (axisRead 3 (eAxis a)) (axisRead 3 (eAxis b)) Q).2
  unfold mpActualSignedNativeMetric mpSignedActualRadialTime
  rw [D]
  fin_cases a <;> fin_cases b <;>
    simp [mpActualSignedQColumn,mpActualSignedQMetric,axisRead,eAxis,S,div_eq_mul_inv]

theorem mp_actual_signed_Q_metric_true_determinant
    (P:MPCenters k) (i:Fin k) (ε:ℝ) (eps:ε^2=1)
    (z:E) (Q:axisRead 2 z∈Ioo (-1:ℝ) 1) (N:P.mpSignedCollarDenominator i (mpActualSignedQPoint z)≠0) :
    (P.mpActualSignedQMetric i ε z).det= -(P.mpSignedCollarMetricAngular i (mpActualSignedQPoint z))^2 := by
  let S:=1-(axisRead 2 z)^2
  have S0:S≠0 := by
    change 1-(axisRead 2 z)^2≠0
    rw [←(kn_original_positive_latitude_radius_and_unit (axisRead 2 z) (axisRead 3 z) Q).2.1]
    exact pow_ne_zero _ (kn_original_positive_latitude_radius_and_unit (axisRead 2 z) (axisRead 3 z) Q).1.ne'
  let A:=P.mpSignedCollarMetricAngular i (mpActualSignedQPoint z)
  let T:=P.mpSignedCollarMetricTime i (mpActualSignedQPoint z)
  let C:=P.mpSignedCollarMetricCross i ε (mpActualSignedQPoint z)
  let R:=P.mpSignedCollarMetricRadial i (mpActualSignedQPoint z)
  have H : T*R-C^2= -1 := P.mpSignedCollar_original_time_radial_determinant i ε eps _ N
  have J : (!![T,C,0,0;C,R,0,0;0,0,A/S,0;0,0,0,A*S]:Matrix Ix4 Ix4 ℝ).det=(T*R-C^2)*A^2 := by
    rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
    norm_num [Matrix.det_fin_three,Matrix.submatrix_apply,Fin.succAbove]
    field_simp [S0]
    ring
  change (!![T,C,0,0;C,R,0,0;0,0,A/S,0;0,0,0,A*S]:Matrix Ix4 Ix4 ℝ).det= -A^2
  rw [J,H,neg_one_mul]

theorem mp_actual_signed_Q_Faraday_is_alternating (P:MPCenters k) (i:Fin k) (ε:ℝ) (z:E) :
    (P.mpActualSignedQFaraday i ε z).transpose= -(P.mpActualSignedQFaraday i ε z) := by
  ext a b
  change P.mpActualSignedQFaraday i ε z b a= -P.mpActualSignedQFaraday i ε z a b
  unfold mpActualSignedQFaraday mpActualSignedNativeFaraday
  ring

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_signed_Q_metric_reads_same_native_tangent_rows
#print axioms EMClassification.MPCenters.mp_actual_signed_Q_metric_true_determinant
#print axioms EMClassification.MPCenters.mp_actual_signed_Q_Faraday_is_alternating
