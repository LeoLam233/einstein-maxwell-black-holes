import TOD2_FORWARD_KN_ACTUAL_THE_TRUE_PURE_ELECTRIC_SPATIAL_HODGE_DENSITY_IGNORES_ARBITRARY_ROTATING_ADM_SHIFT_WITHOUT_ZERO_SHIFT_OR_RADIAL_TANGENCY_M40
import integration_tod3.RecoveryActualClosureOfTheSameRegisteredComplexSecondMaxwellFieldGivesTheWrittenHarmonicEquationForLogLapse

/-! No relation u=log N is imposed. In the nonstatic C30R branch the
true potential is u=log(p+N); Gauss, with the actual shift and
arbitrary positive lapse, gives the harmonicity needed upstream of
the developing map. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford StationaryRotation StationaryRicci ChartCovariance StationaryTransform StationaryPrimitive PairedGeometry
open scoped Topology Manifold Matrix ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4100000

theorem kn_actual_the_true_spatial_Maxwell_equation_for_arbitrary_original_ADM_shift_and_lapse_forces_the_original_electric_log_potential_harmonic
    (G:Cov2) (B:SpaceTimeModel→Two) (h:SpatialCov2) (u N:SpaceModel→ℝ) (X:SpaceModel→Tangent)
    (t:ℝ) (q:SpaceModel) (bd:∀i j,DifferentiableAt ℝ (fun y=>B y i j) (restTimeWrittenSlice t q))
    (closed:dTwo (dChartTwo B (restTimeWrittenSlice t q))=0)
    (reg:∀ᶠ z in 𝓝 q,let y:=restTimeWrittenSlice t z
      let J:=knActualUnitDetADMShear (X z)
      0<N z ∧ 0<(h z).det ∧ IsWrittenSelfDual G B y ∧
        G y=J.transpose*actualRecoveryStaticBlock ((N z)^2) (h z)*J ∧
        readRealTwo B y=actualRecoveryStaticElectricSlots (-(N z)) (fun i=>fderiv ℝ u z (endUnitAxis i))):
    actualRecoveryDensityLaplace h u q=0 := by
  let s:=restTimeWrittenSlice t
  let P:=fun i:Ix3=>fun z:SpaceModel=>(B (s z) (horizontalCyclicFirst i).succ (horizontalCyclicSecond i).succ).im
  let flux:=fun i:Ix3=>fun z:SpaceModel=>actualHorizontalChartDensity h z*actualRecoveryGradient h u z i
  have same (i:Ix3):P i=ᶠ[𝓝 q] flux i:=by
    filter_upwards [reg] with z hz
    obtain ⟨np,det,dual,metric,form⟩:=hz
    let a:Ix4:=(horizontalCyclicFirst i).succ
    let b:Ix4:=(horizontalCyclicSecond i).succ
    have im:physicalPointDual (G (s z)) (readRealTwo B (s z)) 1 a b=(B (s z) a b).im:=by
      rw [physicalPointDual_eq_coord,one_mul,dual.1];rfl
    have eq:=kn_actual_the_original_spatial_Hodge_flux_of_the_true_electric_wedge_is_independent_of_every_rotating_shift_component
      (N z) (h z) (X z) (fun k=>fderiv ℝ u z (endUnitAxis k)) np det i
    change G (s z)=_ at metric
    change readRealTwo B (s z)=_ at form
    rw [metric,form] at im
    change (B (s z) a b).im=Real.sqrt (h z).det*(((h z)⁻¹).mulVec (fun k=>fderiv ℝ u z (endUnitAxis k))) i
    exact im.symm.trans eq
  have deriv (i:Ix3):fderiv ℝ (flux i) q (horizontalSpatialAxis i)=
      (dSlot (fun z=>B z (horizontalCyclicFirst i).succ (horizontalCyclicSecond i).succ) (s q) i.succ).im:=by
    rw [←(same i).fderiv_eq]
    exact actual_recovery_a_true_complex_native_spatial_derivative_is_the_same_imaginary_Maxwell_slot_on_the_constant_clock _ t q i (bd _ _)
  have spatial:=congrArg (fun C:Three=>(C 1 2 3).im) closed
  change (dSlot (fun z=>B z 2 3) (s q) 1+dSlot (fun z=>B z 3 1) (s q) 2+dSlot (fun z=>B z 1 2) (s q) 3).im=0 at spatial
  change (∑i:Ix3,fderiv ℝ (flux i) q (horizontalSpatialAxis i))=0
  simp only [deriv,Fin.sum_univ_three]
  exact spatial

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_true_spatial_Maxwell_equation_for_arbitrary_original_ADM_shift_and_lapse_forces_the_original_electric_log_potential_harmonic
