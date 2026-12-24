import TOD2_FORWARD_KN_ACTUAL_ONE_ORIGINAL_GAUSS_FRAME_ON_THE_ROTATING_BRANCH_ERASES_THE_ENTIRE_FIRST_COMPLEX_FIELD_AND_GIVES_THE_SINGLE_SECOND_FIELD_EINSTEIN_MAXWELL_SYSTEM_BEFORE_ANY_POLAR_PARAMETERS_M44
import integration_tod3.PairedFluxActualShiftedKillingNormalRows
import integration_tod3.StationaryActualCanonicalResidualDerivative

/-! Read d(T-flat) on the actual rotating section. The first complex
Maxwell field vanishes by its own frame cost. At s=0 the exact
coefficient of the second is V2=-p+ib, without any charge division. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd StationaryRicci StationaryTransform ChartCovariance PairedGeometry StationaryRotation StationaryPrimitive SwitchedFlux KNConverse EMClassification.PairedFlux
open scoped Topology Matrix ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_true_Killing_exterior_in_the_original_rotating_source_is_twice_the_actual_second_potential_paired_with_the_closed_second_Maxwell_field
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F H:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F H)
    (b:E→ℝ) (safe:∀z∈Ω,0<1+g z 0 0) (s:ℝ) (sgn:s=1∨s= -1):
    let U:=originalU Er
    let D:=registeredAngleD U (Real.pi/2)
    let w:=actualRecoveryNativeGaugeFromOldMetric g D
    let W:=fun _:ℝ=>w
    let G:=registeredAngleMetric g U W (Real.pi/2)
    let A:=registeredAngleFirst U Φ F H W (Real.pi/2)
    let B:=registeredAngleSecond U H W (Real.pi/2)
    let Ω₀:=actualRecoveryPrescribedNativeSpatialCurvature w U H
    (∀z∈Ω,knActualCanonicalRoundMeasuredGaussAt G (readRealTwo A) (readRealTwo B) Ω₀ s (b z) z) →
      ∀x∈Ω,∀i k:Ix4,
        writtenKillingTwo G (fun _=>eAxis 0) x i k=2*((knActualOriginalReducedSecondPotential Er x).re*(B x i k).re+
          (knActualOriginalReducedSecondPotential Er x).im*(B x i k).im) := by
  intro U D w W G A B Ω₀ cost x hx i k
  let t:=Real.pi/2
  obtain ⟨ws,wt,wc,_⟩:=kn_actual_one_native_rotating_Gauss_frame_per_point_produces_its_own_primitive_and_all_signed_round_Maxwell_rows Ω g Er Φ F H P b safe s sgn cost
  have zero:A x=0:=(kn_actual_the_original_physical_Gauss_frame_gives_the_single_electrovac_tensor_system_and_the_entire_first_field_zero_without_any_radial_registration Ω g Er Φ F H P b safe s sgn cost x hx).1
  have un:U x≠0:=actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator Ω g Er Φ F H P x hx (safe x hx)
  have chi:chiAngle (U x) t≠0:=(kn_sZero_actual_angle_uses_U _).symm ▸ un
  have ed:DifferentiableAt ℝ Er x:=(P.ernst.ernstSmooth.contDiffAt (P.ernst.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have ud:DifferentiableAt ℝ U x:=by change DifferentiableAt ℝ (fun z=>(1-Er z)/2) x;fun_prop
  have us:translationInvariantOn (eAxis 0) U Ω:=by
    intro r x hx hy
    change (1-Er (x+r • eAxis 0))/2=(1-Er x)/2
    rw [P.ernst.ernstStationary r x hx hy]
  have ds:translationInvariantOn (eAxis 0) D Ω:=by
    intro r x hx hy
    change Complex.normSq (chiAngle (U (x+r • eAxis 0)) t)=Complex.normSq (chiAngle (U x) t)
    rw [us r x hx hy]
  have sw (a:Ix4):translationInvariantOn (eAxis 0) (fun z=>w z a) Ω:=by
    intro r x hx hy
    have gg:g (x+r • eAxis 0)=g x:=Matrix.ext (fun i j=>P.gStationary i j r x hx hy)
    change actualRecoveryNativeGaugeFromOldMetric g D (x+r • eAxis 0) a=actualRecoveryNativeGaugeFromOldMetric g D x a
    unfold actualRecoveryNativeGaugeFromOldMetric
    rw [ds r x hx hy,gg]
  have kg (i j:Ix4):chartPartial (fun a=>g a i j) x 0=0:=
    actual_translationInvariant_direction_zero _ _ _ P.ernst.isOpen (P.gStationary i j) ((P.gSmooth i j).differentiableOn (by simp)) x hx
  have kw (i:Ix4):chartOnePartial w x 0 i=0:=actual_translationInvariant_direction_zero _ _ _ P.ernst.isOpen (sw i) ((ws i).differentiableOn (by simp)) x hx
  have curl:=actual_primitiveTheta_as_angle U H t x
  rw [show Real.cos t=0 from Real.cos_pi_div_two] at curl
  have kr:=actual_registered_movedKilling_read g U Φ F H W t x chi (Filter.Eventually.of_forall wt)
    (fun i j=>((P.gSmooth i j).contDiffAt (P.ernst.isOpen.mem_nhds hx)).differentiableAt (by simp)) ud
    (fun i=>((ws i).contDiffAt (P.ernst.isOpen.mem_nhds hx)).differentiableAt (by simp))
    kg kw ((wc x hx).trans curl) (P.correctedKilling x hx)
  have z:=actual_registered_shiftedKilling_is_true_written_exterior g U Φ F H W t x (P.fErnst x hx) chi kr i k
  have ph:writtenAngleQSecond (U x) t=knActualOriginalReducedSecondPotential Er x:=by
    change 1-(1+cosAngle t)/chiAngle (U x) t= -(sinAngle t)*(1-U x)/chiAngle (U x) t
    rw [show cosAngle t=0 by simp [t,cosAngle],show sinAngle t=1 by simp [t,sinAngle],kn_sZero_actual_angle_uses_U]
    field_simp [un]
    ring
  change Real.sin t*writtenKillingTwo G (fun _=>eAxis 0) x i k=
    2*((writtenAngleQFirst (U x) (Φ x) t).re*(A x i k).re+(writtenAngleQFirst (U x) (Φ x) t).im*(A x i k).im+
      (writtenAngleQSecond (U x) t).re*(B x i k).re+(writtenAngleQSecond (U x) t).im*(B x i k).im) at z
  simpa [zero,ph,t,Real.sin_pi_div_two] using z

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_true_Killing_exterior_in_the_original_rotating_source_is_twice_the_actual_second_potential_paired_with_the_closed_second_Maxwell_field
