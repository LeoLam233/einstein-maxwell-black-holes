import TOD2_FORWARD_KN_ACTUAL_THE_GENUINE_SECOND_TRANSFORMED_KILLING_TWO_FORM_READS_ITS_THREE_SPATIAL_MAXWELL_BULK_ROWS_IN_THE_OWN_ORIENTED_NONINTEGR_H6F4CBD91B9_M99
import TOD2_FORWARD_KN_ACTUAL_ONE_POINT_MATCHED_GENUINE_ELECTROVAC_REPRESENTATIVE_PAYS_THE_ENTIRE_MOVING_HORIZONTAL_METRIC_AND_CURVATURE_BRACKET_AT_E_H8E098202DB_M96
import TOD2_FORWARD_KN_ACTUAL_ZERO_TRANSLATION_OF_THE_TRUE_COVARIANT_METRIC_PRODUCES_THE_BILINEAR_KILLING_EQUATION_FOR_THE_GENUINE_TIME_AXIS_AND_EVERY_ARBITRARY_VELOCITY_M45
import integration_tod3.PairedFluxActualProductionDifferentials
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 PairedGeometry SpinClifford StationaryRicci StationaryRotation StationaryTransform SwitchedFlux
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4300000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_original_horizontal_Gauss_stationary_shear_is_a_real_normal_Maxwell_row_of_the_same_integrated_electrovac_chart_not_a_separate_hypothesis_on_the_original_spinor_or_scalar_curvature
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F H:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F H)
    (safe:∀z∈Ω,0<1+g z 0 0) (B:CanonicalRotationPrimitive Ω (originalU Er) H) (x:E) (hx:x∈Ω)
    (e:Ix3→E→E) (n:E→E):
    let U:=originalU Er
    let t:=Real.pi/2
    let G:=registeredAngleMetric g U B.angle t
    let Z₁:=registeredAngleFirst U Φ F H B.angle t
    let Z₂:=registeredAngleSecond U H B.angle t
    let q:=writtenAngleQFirst (U x) (Φ x) t
    let z:=writtenAngleQSecond (U x) t
    let Y:=fun _:E=>eAxis 0
    let J:=(normFrameRows (actualHorizontalGaussFullFrame e n x)).transpose
    let E₂:=actualPairElectricWritten (readRealTwo Z₂) x J
    let B₂:=actualPairMagneticWritten G (readRealTwo Z₂) x J 1
    let E₁:=actualPairElectricWritten (readRealTwo Z₁) x J
    let B₁:=actualPairMagneticWritten G (readRealTwo Z₁) x J 1
    let V:=z.im • E₂-z.re • B₂-qRaw q.re q.im E₁ B₁
    (∀i,chartTrueFieldBracket Y (e i) x=0)→ 0<J.det → ηLorentzFour=J.transpose*G x*J →
      ∀i j,chartB G x (normChartNabla G (e j) x (Y x)) (e i x)= -horizontalCurvatureMatrix V i j:=by
  intro U t G Z₁ Z₂ q z Y J E₂ B₂ E₁ B₁ V stationary plus metric
  have un:U x≠0:=actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator Ω g Er Φ F H P x hx (safe x hx)
  have us:translationInvariantOn (eAxis 0) U Ω:=by
    intro a y hy ay
    change (1-Er _)/2=(1-Er y)/2
    rw [P.ernst.ernstStationary a y hy ay]
  have sta:=(actual_registered_metric_stationary g U B.angle Ω t P.gStationary us (B.stationary (Real.cos t))).2
  have M:MetricConnectionAt G x:=(kn_actual_the_local_electrovac_representative_of_any_true_primitive_on_the_same_regular_original_Ernst_room_already_has_its_smooth_Lorentz_metric_and_actual_Levi_Civita_connection_at_every_native_point Ω g Er Φ F H P safe B).2.2.2 x hx
  have hk:=kn_actual_the_time_axis_of_a_genuinely_stationary_original_box_satisfies_the_Killing_equation_for_all_tangent_vectors G Ω P.ernst.isOpen x hx M sta
  have mu:=kn_actual_the_genuine_stationary_electrovac_representative_pays_its_complete_spatial_Killing_exterior_in_any_original_oriented_normal_tetrad_from_the_real_and_dual_parts_of_both_of_its_own_original_transformed_fields Ω g Er Φ F H P B x hx un J plus metric
  intro i j
  have tr:=trueAmbientTorsion_reads_fieldBracket G x M Y (e j)
  rw [stationary,sub_eq_zero] at tr
  rw [tr]
  have Jrow:=actual_normal_frame_pulled_bilinear_on_columns (writtenKillingTwo G Y) x (actualHorizontalGaussFullFrame e n x) j.succ i.succ
  change (J.transpose*writtenKillingTwo G Y x*J) j.succ i.succ=chartB (writtenKillingTwo G Y) x (e j x) (e i x) at Jrow
  rw [actual_writtenKillingTwo_on_real_mixed_directions G Y x _ _ M (differentiableAt_const _) hk] at Jrow
  have a:=mu j i
  change (J.transpose*writtenKillingTwo G Y x*J) j.succ i.succ/2=horizontalCurvatureMatrix V j i at a
  rw [Jrow] at a
  have anti:horizontalCurvatureMatrix V j i= -horizontalCurvatureMatrix V i j:=by
    fin_cases i <;> fin_cases j <;> simp [horizontalCurvatureMatrix]
  linarith only [a,anti]
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_original_horizontal_Gauss_stationary_shear_is_a_real_normal_Maxwell_row_of_the_same_integrated_electrovac_chart_not_a_separate_hypothesis_on_the_original_spinor_or_scalar_curvature
