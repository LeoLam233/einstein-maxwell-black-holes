import C30RTod5TheSamePhysicalOpticalLorentzFactorHasItsExactVanishingAmplitudeFactorAndAGenuineSmoothRegularRemainder
import C30RTod5TheSameAnnulusAmplitudePaysTheActualUniformPressureChamberWithItsOriginalOpticalRadiusR2
import C30RTod5TheSameActualAffineAnnularWordsReturnEveryPhysicalFrechetRateWithoutChangingTheHeightOrItsPoleR2

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix
open Tod3.RestHarmonic Tod3.SpinClifford
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
local notation "P" => C30RTod5ActualAnnularPrimitive

def c30rTod5LiteralPhysicalOpticalFactorCorrection
    (γ:SpatialCov2)(l s:SpaceModel→ℝ)(θ p:SpaceModel→Ix3→ℝ)(z:SpaceModel):ℝ:=
  (Real.sqrt (1-actualOuterNativePressureNormSquare (γ z) (l z) (s z) (θ z) (p z)))⁻¹-1

theorem c30rTod5_the_literal_annular_physical_pressure_is_the_same_at_every_true_positive_amplitude
    (γ:Matrix Ix3 Ix3 ℝ)(l s ρ ε:ℝ)(θ p:Ix3→ℝ)
    (g0:0<γ 0 0)(l0:0<l)(r0:0<ρ)(e0:0<ε):
    let c:=ρ/ε
    let z:P:=(((fun i j=>γ i j),((ρ^2*(γ 0 0/l^2),s),ε)),(c • θ,c • p))
    c30rTod5ActualOpticalPrimitiveQ z=actualOuterNativePressureNormSquare γ l s θ p:=by
  intro c z
  have lam:c30rTod5AnnularPrimitiveLambda z=l/c:=
    c30rTod5_the_actual_scaled_optical_radius_is_reconstructed_from_its_exact_positive_orbit_slot
      _ _ _ _ g0 l0 r0 e0
  have mat:c30rTod5AnnularPrimitiveGamma z=γ:=rfl
  unfold c30rTod5ActualOpticalPrimitiveQ c30rTod5ActualAnnularPrimitiveRead
  rw [mat,lam]
  change actualOuterPressureDataNormSquare (actualOuterSameNativePressureData γ (l/c) s (c • θ) (c • p))=_
  rw [(actualOuter_parameter_data_reads_exactly_same_native_pressure _ _ _ _ _ (0:Ix3)).1]
  exact (c30rTod5_the_same_native_pressure_norm_is_unchanged_and_current_scales_by_the_actual_amplitude_ratio
    γ l s c (div_pos r0 e0).ne' θ p).1

theorem c30rTod5_the_retained_optical_orbit_slot_has_one_positive_floor_before_the_height_is_read
    (g l ρ κ:ℝ)(g0:(1/2:ℝ)≤g)(l0:0<l)(r0:0<ρ)(k0:0<κ)(h:l≤8*κ*ρ):
    1/(128*κ^2)≤ρ^2*(g/l^2):=by
  rw [←mul_div_assoc]
  apply (le_div_iff₀ (pow_pos l0 2)).2
  calc
    _ ≤ (1/(128*κ^2))*(8*κ*ρ)^2:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ l0.le h 2) (by positivity)
    _ = ρ^2*(1/2:ℝ):=by field_simp [k0.ne'];ring
    _ ≤ _:=mul_le_mul_of_nonneg_left g0 (sq_nonneg _)

theorem c30rTod5_the_original_half_order_amplitude_square_is_the_true_inverse_cartesian_radius
    (x:SpaceModel)(r0:0<‖x‖):
    (‖x‖^(-(1/2):ℝ))^2=(‖x‖)⁻¹:=by
  rw [←Real.rpow_two,←Real.rpow_mul r0.le,show (-(1/2):ℝ)*2= -1 by norm_num,
    Real.rpow_neg r0.le,Real.rpow_one]

theorem c30rTod5_the_actual_unscaled_optical_correction_has_its_true_affine_annular_smoothness_back_in_the_native_chart
    (v:SpaceModel→ℝ)(S:ℝ)(S1:1≤S)
    (h:∀x:SpaceModel,S<‖x‖→ContDiffOn ℝ ∞ (fun y=>v (actualGraphOuterDilation x (‖x‖/4) y))
      (ball (0:SpaceModel) 2)):
    ContDiffOn ℝ ∞ v (restActualExteriorOpen S):=by
  intro x hx
  have hR:S<‖x‖:=hx
  let ρ:=‖x‖/4
  have r0:0<ρ:=div_pos (zero_lt_one.trans (S1.trans_lt hR)) (by norm_num)
  let g:SpaceModel→SpaceModel:=fun y=>ρ⁻¹ • (y-x)
  let f:SpaceModel→ℝ:=fun y=>v (actualGraphOuterDilation x ρ y)
  have g0:g x=0:=by simp [g]
  have gs:ContDiff ℝ ∞ g:=(contDiff_id.sub contDiff_const).const_smul _
  have hfs:ContDiffAt ℝ ∞ f (g x):=(h x hR).contDiffAt
    (isOpen_ball.mem_nhds (by rw [g0];exact mem_ball_self (by norm_num)))
  have idf:f∘g=v:=by
    funext y
    change v (x+ρ • (ρ⁻¹ • (y-x)))=v y
    rw [smul_smul,mul_inv_cancel₀ r0.ne',one_smul]
    abel
  have ho:ContDiffAt ℝ ∞ (f∘g) x:=hfs.comp x gs.contDiffAt
  rw [idf] at ho
  exact ho.contDiffWithinAt

#print axioms c30rTod5_the_literal_annular_physical_pressure_is_the_same_at_every_true_positive_amplitude
#print axioms c30rTod5_the_retained_optical_orbit_slot_has_one_positive_floor_before_the_height_is_read
#print axioms c30rTod5_the_original_half_order_amplitude_square_is_the_true_inverse_cartesian_radius
#print axioms c30rTod5_the_actual_unscaled_optical_correction_has_its_true_affine_annular_smoothness_back_in_the_native_chart
end
end EMClassification.Tod4
