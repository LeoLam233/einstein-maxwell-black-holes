import TOD2_FORWARD_KN_ACTUAL_THE_CANONICAL_ORIGINAL_PRIMITIVE_AND_THE_TWO_TRUE_ROUND_FIELDS_ARE_FORCED_BY_ONE_MEASURED_SPIN_SLOT_IN_EACH_PHYSICAL_FRAME_M38
import TOD2_FORWARD_KN_ACTUAL_THE_REAL_RADIAL_AND_AXIAL_COORDINATES_ARE_THE_PARTS_OF_THE_SAME_REGISTERED_SECOND_POTENTIAL_AND_DETERMINE_U_EVEN_AT_ZERO_CHARGE_M39
import integration_tod3.RecoveryActualOnePhysicalZeroCostThroughoutAnOriginalWindowBuildsAllStaticFieldAndLapseRowsOfItsRealChart

/-! Before imposing any polar coordinates, use one actual vanishing
Gauss cost. It gives a purely electric second field with all spatial
slots zero, the real temporal slots equal minus the true gradient of
p=-Re(Phi2), and the entire complex second field is closed. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd StationaryRicci StationaryTransform ChartCovariance PairedGeometry StationaryRotation StationaryPrimitive SwitchedFlux KNConverse EMClassification.PairedFlux
open scoped Topology Matrix ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_original_rotating_Gauss_cost_on_native_nonradial_windows_forces_both_spatial_vanish_and_true_potential_derivative_of_the_closed_second_field
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F H:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F H)
    (b:E→ℝ) (safe:∀z∈Ω,0<1+g z 0 0) (s:ℝ) (sgn:s=1∨s= -1):
    let U:=originalU Er
    let D:=registeredAngleD U (Real.pi/2)
    let w:=actualRecoveryNativeGaugeFromOldMetric g D
    let W:=fun _:ℝ=>w
    let G:=registeredAngleMetric g U W (Real.pi/2)
    let A:=registeredAngleFirst U Φ F H W (Real.pi/2)
    let B:=registeredAngleSecond U H W (Real.pi/2)
    let p:=fun z:E=> -(knActualOriginalReducedSecondPotential Er z).re
    let Ω₀:=actualRecoveryPrescribedNativeSpatialCurvature w U H
    (∀z∈Ω,knActualCanonicalRoundMeasuredGaussAt G (readRealTwo A) (readRealTwo B) Ω₀ s (b z) z) →
      ∀x∈Ω,IsWrittenSelfDual G B x ∧ (∀i j,DifferentiableAt ℝ (fun z=>B z i j) x) ∧ dTwo (dChartTwo B x)=0 ∧
        (∀i j:Ix4,readRealTwo B x i j= -readRealTwo B x j i) ∧
        (∀i j:Ix3,readRealTwo B x i.succ j.succ=0) ∧
        ∀i:Ix3,readRealTwo B x 0 i.succ= -fderiv ℝ p x (eAxis i.succ) := by
  intro U D w W G A B p Ω₀ measured x hx
  obtain ⟨ws,wt,wc,_⟩:=kn_actual_one_native_rotating_Gauss_frame_per_point_produces_its_own_primitive_and_all_signed_round_Maxwell_rows Ω g Er Φ F H P b safe s sgn measured
  have un:U x≠0:=actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator Ω g Er Φ F H P x hx (safe x hx)
  obtain ⟨phys,_,dual,_,sk⟩:=actual_recovery_prescribed_zero_angle_rotation_has_both_complex_duals Ω g Er Φ F H P w ws (fun z _=>wt z) wc x hx un
  obtain ⟨bd,bc⟩:=actual_recovery_the_complex_second_field_on_the_prescribed_original_primitive_is_differentiable_and_closed_as_a_single_twoform Ω g Er Φ F H P w ws (fun z _=>wt z) wc x hx un
  obtain ⟨J,K,X,a,j,p₀,m,gj,js,j0,jS,jn,np,nm,mp,mass,iv,cv,zero⟩:=measured x hx
  have mag:actualPairMagneticWritten G (readRealTwo B) x J s=0:=(actual_same_paired_defect_zero_erases_original_fields _ zero).2.2.2.2
  have cr (i:Ix3):(J.transpose*physicalPointDual (G x) (readRealTwo B x) s*J) 0 i.succ=0:=by
    have z:=congrFun mag i
    change -((J.transpose*physicalPointDual (G x) (readRealTwo B x) s*J) 0 i.succ)=0 at z
    exact neg_eq_zero.mp z
  have alt (i k:Ix4):readRealTwo B x i k= -readRealTwo B x k i:=congrArg Complex.re (sk i k)
  refine ⟨dual,bd,bc,alt,?_,?_⟩
  · intro i k
    have h:=actual_recovery_same_adapted_second_is_negative_clock_wedge_normal_electric (G x) (readRealTwo B x) J s (restMassTrueGraphLapse G x)
      sgn phys.1.1 js gj alt np.ne' j0 jS cr (frameUnit i.succ) (frameUnit k.succ)
    simpa only [frameTwoEval_axes,show frameUnit i.succ 0=(0:ℝ) by simp [frameUnit,Fin.succ_ne_zero],
      show frameUnit k.succ 0=(0:ℝ) by simp [frameUnit,Fin.succ_ne_zero],zero_mul,sub_zero,mul_zero] using h
  · let V:=knActualOriginalReducedSecondPotential Er
    have form (z:E):V z= -(1-U z)/U z:=by
      change -(sinAngle (Real.pi/2))*(1-U z)/chiAngle (U z) (Real.pi/2)=_
      rw [kn_sZero_actual_angle_uses_U,show sinAngle (Real.pi/2)=1 by simp [sinAngle],neg_one_mul]
    have ed:DifferentiableAt ℝ Er x:=(P.ernst.ernstSmooth.contDiffAt (P.ernst.isOpen.mem_nhds hx)).differentiableAt (by simp)
    have ud:DifferentiableAt ℝ U x:=by change DifferentiableAt ℝ (fun z=>(1-Er z)/2) x;fun_prop
    have vd:DifferentiableAt ℝ V x:=by
      rw [show V=(fun z=> -(1-U z)/U z) from funext form]
      have k:DifferentiableAt ℂ (fun z:ℂ=> -(1-z)/z) (U x):=by fun_prop (disch := assumption)
      exact (k.restrictScalars ℝ).comp x ud
    have pj:HasFDerivAt p (-(Complex.reCLM.comp (fderiv ℝ V x))) x:=(Complex.reCLM.hasFDerivAt.comp x vd.hasFDerivAt).neg
    intro i
    have slot:=congrFun phys.2.2 i.succ
    change iTwo (realToComplexSlot stationTime) (B x) i.succ=fderiv ℝ V x (eAxis i.succ) at slot
    rw [show iTwo (realToComplexSlot stationTime) (B x) i.succ=B x 0 i.succ by simp [iTwo,realToComplexSlot,stationTime,Fin.sum_univ_succ]] at slot
    rw [pj.fderiv]
    change (B x 0 i.succ).re= -(-((fderiv ℝ V x (eAxis i.succ)).re))
    rw [neg_neg]
    exact congrArg Complex.re slot

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_original_rotating_Gauss_cost_on_native_nonradial_windows_forces_both_spatial_vanish_and_true_potential_derivative_of_the_closed_second_field
