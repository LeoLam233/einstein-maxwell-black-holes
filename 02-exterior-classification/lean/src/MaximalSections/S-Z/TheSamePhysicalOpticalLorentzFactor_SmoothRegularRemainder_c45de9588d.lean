import C30RTod5TheSameFinitePhysicalOpticalAnnularSlotsPayAllJointPressureJetsBeforeTheGraphSlopeIsInsertedR2

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix ContinuousLinearMap
open Tod3.StationaryTransform Tod3.RestHarmonic Tod3.SpinWeak
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
local notation "P" => C30RTod5ActualAnnularPrimitive

def c30rTod5UnitAmplitudeInTheSameOpticalSlots (z:P):P:=
  ((z.1.1,(z.1.2.1,1)),z.2)

def c30rTod5ActualOpticalPrimitiveQ (z:P):ℝ:=
  actualOuterPressureDataNormSquare (c30rTod5ActualAnnularPrimitiveRead z)

def c30rTod5RegularOpticalLorentzCorrection (z:P):ℝ:=
  c30rTod5ActualOpticalPrimitiveQ (c30rTod5UnitAmplitudeInTheSameOpticalSlots z)/
    (Real.sqrt (1-c30rTod5ActualOpticalPrimitiveQ z)*
      (1+Real.sqrt (1-c30rTod5ActualOpticalPrimitiveQ z)))

/-- Removing the numerical height amplitude from the optical column
only removes its square from the native pressure defect. -/
theorem c30rTod5_the_literal_optical_pressure_square_owns_its_exact_quadratic_amplitude_factor (z:P):
    c30rTod5ActualOpticalPrimitiveQ z=z.1.2.2^2*
      c30rTod5ActualOpticalPrimitiveQ (c30rTod5UnitAmplitudeInTheSameOpticalSlots z):=by
  unfold c30rTod5ActualOpticalPrimitiveQ c30rTod5ActualAnnularPrimitiveRead
  rw [(actualOuter_parameter_data_reads_exactly_same_native_pressure _ _ _ _ _ (0:Ix3)).1,
    (actualOuter_parameter_data_reads_exactly_same_native_pressure _ _ _ _ _ (0:Ix3)).1]
  unfold actualOuterNativePressureNormSquare
  simp only [c30rTod5UnitAmplitudeInTheSameOpticalSlots,c30rTod5AnnularPrimitiveGamma,
    c30rTod5AnnularPrimitiveLambda,one_mul,mul_pow]
  ring

/-- The normalized correction stays smooth even at zero amplitude.
No division by that amplitude is used in this definition. -/
theorem c30rTod5_the_same_original_optical_primitive_has_a_smooth_regular_Lorentz_correction_on_its_true_positive_room:
    let O₀:={z:P | 0<(c30rTod5AnnularPrimitiveGamma z).det ∧ 0<z.1.1 0 0 ∧ 0<z.1.2.1.1}
    let O:=O₀∩{z:P | 0<1-c30rTod5ActualOpticalPrimitiveQ z}
    IsOpen O ∧ ContDiffOn ℝ ∞ c30rTod5RegularOpticalLorentzCorrection O:=by
  intro O₀ O
  obtain ⟨_,open0,sm0⟩:=c30rTod5_the_genuine_primitive_optical_annulus_has_its_smooth_measured_pressure_preprocessing
  obtain ⟨q,_qO,_qRows⟩:=actualOuter_parameter_pressure_room_has_true_smooth_rows
  have sq:ContDiffOn ℝ ∞ c30rTod5ActualOpticalPrimitiveQ O₀:=q.contDiffOn.comp sm0 (fun _ _=>mem_univ _)
  let Qset:={z:P|0<1-c30rTod5ActualOpticalPrimitiveQ z}
  have openO:IsOpen O:=by
    have openReal:IsOpen {a:ℝ | 0<1-a}:=isOpen_lt continuous_const (continuous_const.sub continuous_id)
    exact sq.continuousOn.isOpen_inter_preimage open0 openReal
  refine ⟨openO,?_⟩
  have un:ContDiff ℝ ∞ c30rTod5UnitAmplitudeInTheSameOpticalSlots:=
    (contDiff_fst.fst.prodMk (contDiff_fst.snd.fst.prodMk contDiff_const)).prodMk contDiff_snd
  have inj:MapsTo c30rTod5UnitAmplitudeInTheSameOpticalSlots O O₀:=fun _ h=>h.1
  have uq:ContDiffOn ℝ ∞ (c30rTod5ActualOpticalPrimitiveQ∘c30rTod5UnitAmplitudeInTheSameOpticalSlots) O:=
    sq.comp un.contDiffOn inj
  intro z hz
  have qa:= (sq.mono (show O⊆O₀ from inter_subset_left)).contDiffAt (openO.mem_nhds hz)
  have hq:0<1-c30rTod5ActualOpticalPrimitiveQ z:=hz.2
  have sa:ContDiffAt ℝ ∞ (fun w=>Real.sqrt (1-c30rTod5ActualOpticalPrimitiveQ w)) z:=
    (contDiffAt_const.sub qa).sqrt hq.ne'
  have pos:0<Real.sqrt (1-c30rTod5ActualOpticalPrimitiveQ z):=Real.sqrt_pos.mpr hq
  exact ((uq.contDiffAt (openO.mem_nhds hz)).div
    (sa.mul (contDiffAt_const.add sa)) (mul_pos pos (add_pos zero_lt_one pos)).ne').contDiffWithinAt

/-- This is the original value of `(1-Q)^{-1/2}-1`, not a further
metric perturbation, and the factor is exactly the true amplitude. -/
theorem c30rTod5_the_same_physical_Lorentz_factor_minus_one_is_the_exact_amplitude_square_times_its_smooth_correction
    (z:P)(hz:0<1-c30rTod5ActualOpticalPrimitiveQ z):
    (Real.sqrt (1-c30rTod5ActualOpticalPrimitiveQ z))⁻¹-1=
      z.1.2.2^2*c30rTod5RegularOpticalLorentzCorrection z:=by
  let R:=Real.sqrt (1-c30rTod5ActualOpticalPrimitiveQ z)
  have Rp:0<R:=Real.sqrt_pos.mpr hz
  have R2:R^2=1-c30rTod5ActualOpticalPrimitiveQ z:=Real.sq_sqrt hz.le
  have eq:c30rTod5ActualOpticalPrimitiveQ z=1-R^2:=by linarith only [R2]
  change R⁻¹-1=z.1.2.2^2*(c30rTod5ActualOpticalPrimitiveQ
    (c30rTod5UnitAmplitudeInTheSameOpticalSlots z)/(R*(1+R)))
  rw [←mul_div_assoc,←c30rTod5_the_literal_optical_pressure_square_owns_its_exact_quadratic_amplitude_factor,eq]
  have rpadd:0<1+R:=add_pos zero_lt_one Rp
  field_simp [Rp.ne',rpadd.ne'] <;> ring

#print axioms c30rTod5_the_literal_optical_pressure_square_owns_its_exact_quadratic_amplitude_factor
#print axioms c30rTod5_the_same_original_optical_primitive_has_a_smooth_regular_Lorentz_correction_on_its_true_positive_room
#print axioms c30rTod5_the_same_physical_Lorentz_factor_minus_one_is_the_exact_amplitude_square_times_its_smooth_correction
end
end EMClassification.Tod4
