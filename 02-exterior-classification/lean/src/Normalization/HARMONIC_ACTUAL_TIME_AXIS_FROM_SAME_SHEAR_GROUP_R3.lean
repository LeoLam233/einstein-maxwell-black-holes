import integration_tod3.RestActualBornHarmonicPhysicalChart
import TOD2_NORM_HARMONIC_ACTUAL_GLOBAL_ORBIT_SHEAR_R3

/-! A true time-preserving triangular inverse is read in the
original four physical Cartesian slots, not just topologically. -/
namespace EMClassification
open Set Filter Function
open EMClassification.Tod3.StationaryTransform EMClassification.Tod3.RestHarmonic
open scoped ContDiff Topology NNReal
noncomputable section
set_option autoImplicit false

theorem norm_actual_original_inverse_time_shift_produces_literal_time_column
    (f:SpaceTimeModel→SpaceTimeModel) (V:Set SpaceTimeModel)
    (o:IsOpen V) (C:ContDiffOn ℝ ∞ f V)
    (time:∀x∈V,∀ᶠ t in 𝓝 (0:ℝ),f (x+t • eAxis 0)=f x+t • eAxis 0) :
    restActualKeepsStationaryTime f V := by
  intro x X a
  let v:=eAxis 0
  let P:=fun t:ℝ=>x+t • v
  have P0 : P 0=x := by simp [P]
  have Pd : HasDerivAt P v (0:ℝ) := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have F : DifferentiableAt ℝ f (P 0) := P0.symm ▸ ((C x X).contDiffAt (o.mem_nhds X)).differentiableAt (by simp)
  have fd := F.hasFDerivAt.comp_hasDerivAt 0 Pd
  have gx : HasDerivAt (fun t:ℝ=>f x+t • v) v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add (f x))
  have I : f ∘ P=ᶠ[𝓝 (0:ℝ)] (fun t=>f x+t • v) := time x X
  have R : (fderiv ℝ f x) v=v := by
    have W := I.deriv_eq
    rw [fd.deriv,gx.deriv] at W
    simpa only [P0] using W
  have F₀ : DifferentiableAt ℝ f x := ((C x X).contDiffAt (o.mem_nhds X)).differentiableAt (by simp)
  have D := (axisRead a).hasFDerivAt.comp x F₀.hasFDerivAt
  change chartPartial (fun y=>f y a) x 0=(if a=0 then 1 else 0)
  unfold chartPartial
  change fderiv ℝ ((axisRead a) ∘ f) x v=_
  rw [D.fderiv,ContinuousLinearMap.comp_apply,R]
  by_cases A:a=0
  · subst a
    simp [v,axisRead,eAxis]
  · simp [v,axisRead,eAxis,A]

theorem norm_actual_rest_orbit_shear_inverse_translates_original_time
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (u:E→E) (a:E→ℝ) (q:ℝ≥0) (q1:q<1) (L:LipschitzWith q u) (C:Continuous a)
    (t:ℝ) (x:ℝ×E) :
    let K:=normActualRestOrbitShear u a q q1 L C
    K.symm (x.1+t,x.2)=((K.symm x).1+t,(K.symm x).2) := by
  intro K
  apply K.injective
  rw [K.apply_symm_apply]
  simpa only [K,K.apply_symm_apply] using
    (norm_actual_rest_orbit_shear_shifts_same_original_time u a q q1 L C t (K.symm x)).symm

end
end EMClassification
#print axioms EMClassification.norm_actual_original_inverse_time_shift_produces_literal_time_column
#print axioms EMClassification.norm_actual_rest_orbit_shear_inverse_translates_original_time

