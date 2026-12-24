import integration_tod3.RecoveryActualTheOriginalStaticElectricWedgeHasTheTrueSpatialMaxwellHodgeDensityForItsLogLapse
import integration_tod3.RecoveryActualEqualityHarmonicWrittenSameE

namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 RestHarmonic SpinClifford StationaryRotation StationaryRicci ChartCovariance StationaryTransform StationaryPrimitive PairedGeometry
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000

theorem actual_recovery_a_true_complex_native_spatial_derivative_is_the_same_imaginary_Maxwell_slot_on_the_constant_clock
    (B:SpaceTimeModel→ℂ) (t:ℝ) (q:SpaceModel) (i:Ix3) (diff:DifferentiableAt ℝ B (restTimeWrittenSlice t q)) :
    fderiv ℝ (fun x=>(B (restTimeWrittenSlice t x)).im) q (horizontalSpatialAxis i)=
      (fderiv ℝ B (restTimeWrittenSlice t q) (eAxis i.succ)).im := by
  have ax:horizontalSpatialAxis i=endUnitAxis i:=by
    apply PiLp.ext;intro a
    change (if a=i then (1:ℝ) else 0)=(if i=a then 1 else 0)
    by_cases eq:a=i
    · rw [eq]
    · simp [eq,Ne.symm eq]
  have deriv:=Complex.imCLM.hasFDerivAt.comp q (diff.hasFDerivAt.comp q (rest_time_written_slice_hasFDerivAt t q))
  change fderiv ℝ (Complex.imCLM ∘ (B ∘ restTimeWrittenSlice t)) q (horizontalSpatialAxis i)=_
  rw [deriv.fderiv,ax]
  change (fderiv ℝ B (restTimeWrittenSlice t q) (restSpatialToSpaceTime (endUnitAxis i))).im=_
  rw [rest_spatial_to_true_axes]

theorem actual_recovery_the_second_true_Maxwell_closure_forces_the_original_written_harmonic_equation_with_no_independent_divergence
    (G:Cov2) (B:SpaceTimeModel→Two) (h:SpatialCov2) (u:SpaceModel→ℝ)
    (t:ℝ) (q:SpaceModel)
    (bd:∀i j,DifferentiableAt ℝ (fun y=>B y i j) (restTimeWrittenSlice t q))
    (closed:dTwo (dChartTwo B (restTimeWrittenSlice t q))=0)
    (reg:∀ᶠ z in 𝓝 q,
      IsWrittenSelfDual G B (restTimeWrittenSlice t z) ∧ 0<(h z).det ∧
      G (restTimeWrittenSlice t z)=actualRecoveryStaticBlock ((Real.exp (u z))^2) (h z) ∧
      readRealTwo B (restTimeWrittenSlice t z)=actualRecoveryStaticElectricSlots (-(Real.exp (u z))) (fun i=>fderiv ℝ u z (endUnitAxis i))) :
    actualRecoveryDensityLaplace h u q=0 := by
  let s:=restTimeWrittenSlice t
  let P:=fun i:Ix3=>fun z:SpaceModel=>(B (s z) (horizontalCyclicFirst i).succ (horizontalCyclicSecond i).succ).im
  let flux:=fun i:Ix3=>fun z:SpaceModel=>actualHorizontalChartDensity h z*actualRecoveryGradient h u z i
  have same (i:Ix3):P i=ᶠ[𝓝 q] flux i:=by
    filter_upwards [reg] with z hz
    obtain ⟨dual,det,metric,form⟩:=hz
    let a:Ix4:=(horizontalCyclicFirst i).succ
    let b:Ix4:=(horizontalCyclicSecond i).succ
    have im:physicalPointDual (G (s z)) (readRealTwo B (s z)) 1 a b=(B (s z) a b).im:=by
      rw [physicalPointDual_eq_coord,one_mul,dual.1];rfl
    have eq:=actual_recovery_native_static_Maxwell_Hodge_on_the_real_slice_is_exactly_its_oriented_log_lapse_flux_density
      (Real.exp (u z)) (h z) (fun j=>fderiv ℝ u z (endUnitAxis j)) (Real.exp_pos _) det 1 i
    change G (s z)=_ at metric
    change readRealTwo B (s z)=_ at form
    rw [metric,form] at im
    change (B (s z) a b).im=Real.sqrt (h z).det*(((h z)⁻¹).mulVec (fun j=>fderiv ℝ u z (endUnitAxis j))) i
    rw [←im];simpa only [one_mul,Matrix.mulVec,dotProduct] using eq
  have deriv (i:Ix3):fderiv ℝ (flux i) q (horizontalSpatialAxis i)=
      (dSlot (fun z=>B z (horizontalCyclicFirst i).succ (horizontalCyclicSecond i).succ) (s q) i.succ).im:=by
    rw [←(same i).fderiv_eq]
    exact actual_recovery_a_true_complex_native_spatial_derivative_is_the_same_imaginary_Maxwell_slot_on_the_constant_clock _ t q i (bd _ _)
  have spatial:=congrArg (fun C:Three=>(C 1 2 3).im) closed
  change (dSlot (fun z=>B z 2 3) (s q) 1+dSlot (fun z=>B z 3 1) (s q) 2+dSlot (fun z=>B z 1 2) (s q) 3).im=0 at spatial
  change (∑i:Ix3,fderiv ℝ (flux i) q (horizontalSpatialAxis i))=0
  simp only [deriv,Fin.sum_univ_three]
  exact spatial

#print axioms actual_recovery_a_true_complex_native_spatial_derivative_is_the_same_imaginary_Maxwell_slot_on_the_constant_clock
#print axioms actual_recovery_the_second_true_Maxwell_closure_forces_the_original_written_harmonic_equation_with_no_independent_divergence
end
end EMClassification.Tod3.Recovery