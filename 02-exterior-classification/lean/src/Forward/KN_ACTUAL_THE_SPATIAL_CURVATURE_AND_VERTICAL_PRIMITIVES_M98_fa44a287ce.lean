import TOD2_FORWARD_KN_ACTUAL_EVERY_GENUINE_ORIGINAL_ELECTROVAC_SOURCE_ROOM_PAYS_THE_COMPLETE_SPATIAL_B_PLUS_Q_EQUALS_M_C_CURVATURE_IDENTITY_OF_THE_P_H2A2FFBC69F_M98
import integration_tod3.RecoveryActualTheGenuineStaticGaugeMeasuresItsThreePhysicalCurvatureRowsBeforeAnyPrimitiveExists
namespace EMClassification.Tod3.Recovery
open Tod4 RestHarmonic SpinClifford PairedGeometry StationaryRicci StationaryTransform StationaryPrimitive KNConverse
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

def knActualElectromagneticCurvatureFourRead (m:ℝ) (q:ℂ) (A B:Two):FourMatrix:=
  fun i j=> -((B i j).re+q.re*(A i j).re+q.im*(A i j).im)/m

def knActualOriginalElectricBookTwoRead (m b:ℝ) (q:ℂ) (A B:Two):FourMatrix:=
  fun i j=>(B i j).im-(b/2)*knActualElectromagneticCurvatureFourRead m q A B i j

theorem kn_actual_every_original_raw_room_reads_its_unintegrated_horizontal_curvature_and_its_paired_electric_density_as_spatial_restrictions_of_the_same_two_projective_spacetime_fields_without_gluing_any_gauge_primitives
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F H:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F H)
    (y:E) (hy:y∈Ω) (gap:0<1+g y 0 0):
    let U:=originalU Er
    let t:=Real.pi/2
    let d:=registeredAngleD U t
    let w:=actualRecoveryNativeGaugeFromOldMetric g d
    let A:=registeredAngleFirst U Φ F H (fun _=>w) t y
    let B:=registeredAngleSecond U H (fun _=>w) t y
    let m:=(1+g y 0 0)/(2*d y)
    let q:=writtenAngleQFirst (U y) (Φ y) t
    let C:=actualRecoveryPrescribedNativeSpatialCurvature w U H y
    0<m ∧ (∀i j:Ix3,knActualElectromagneticCurvatureFourRead m q A B i.succ j.succ=C i j) ∧
    ∀β ρ:ℝ,horizontalCurvatureDensityRead ρ (fun i j:Ix3=>knActualOriginalElectricBookTwoRead m β q A B i.succ j.succ)=
      horizontalCurvatureDensityRead ρ (fun i j:Ix3=>(B i.succ j.succ).im)-(β/2) • horizontalCurvatureDensityRead ρ C:=by
  intro U t d w A B m q C
  have un:=actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator Ω g Er Φ F H P y hy gap
  have den:d y=Complex.normSq (U y):=by change Complex.normSq (chiAngle (U y) t)=_;rw [kn_sZero_actual_angle_uses_U]
  have mp:0<m:=by unfold m;rw [den];exact div_pos gap (mul_pos (by norm_num) (Complex.normSq_pos.mpr un))
  have cf(i j:Ix3):knActualElectromagneticCurvatureFourRead m q A B i.succ j.succ=C i j:=by
    have z:=kn_actual_one_genuine_Ernst_Maxwell_room_produces_the_horizontal_curvature_field_identity_for_its_own_two_complex_fields_and_native_prescribed_gauge_with_no_external_Killing_curl_or_mass_or_spin_registration Ω g Er Φ F H P y hy un gap.ne' i j
    change (B i.succ j.succ+star q*A i.succ j.succ).re= -((1- -(g y 0 0))/(2*d y))*C i j at z
    rw [sub_neg_eq_add,Complex.add_re,Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im] at z
    change -((B i.succ j.succ).re+q.re*(A i.succ j.succ).re+q.im*(A i.succ j.succ).im)/m=C i j
    apply (div_eq_iff mp.ne').2
    change (B i.succ j.succ).re+(q.re*(A i.succ j.succ).re-(-q.im)*(A i.succ j.succ).im)= -m*C i j at z
    linarith only [z]
  refine ⟨mp,cf,?_⟩
  intro β ρ
  funext i
  change ((_-(β/2)*knActualElectromagneticCurvatureFourRead m q A B (horizontalCyclicFirst i).succ (horizontalCyclicSecond i).succ)/ρ)=_ /ρ-(β/2)*(_/ρ)
  rw [cf];ring

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_every_original_raw_room_reads_its_unintegrated_horizontal_curvature_and_its_paired_electric_density_as_spatial_restrictions_of_the_same_two_projective_spacetime_fields_without_gluing_any_gauge_primitives
