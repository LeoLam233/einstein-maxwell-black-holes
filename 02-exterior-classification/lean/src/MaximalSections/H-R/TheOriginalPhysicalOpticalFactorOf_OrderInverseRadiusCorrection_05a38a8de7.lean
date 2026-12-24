import C30RTod5AnyActualOpticalAnnularNormalizationPaysItsSameOriginalLorentzFactorAtEveryOrderWithItsExactAmplitudeR4
import C30RTod5TheSameActualOpticalCoefficientsAndTheirMeasuredSlopeHaveOneLiteralAnnularPrimitiveWithAllJetsR2
import C30RTod5TheSameActualAffineAnnularWordsReturnEveryPhysicalFrechetRateWithoutChangingTheHeightOrItsPoleR2

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix
open Tod3.RestHarmonic Tod3.SpinClifford
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel

theorem c30rTod5_the_same_actual_harmonic_graph_and_original_optical_coefficients_pay_their_full_Lorentz_factor_remainder
    (γ:SpatialCov2)(l s:V→ℝ)(θ p:V→Ix3→ℝ)(R κ:ℝ)(kp:0<κ)
    (gs:∀i j,ContDiffOn ℝ ∞ (fun x=>γ x i j) (restActualExteriorOpen R) ∧
      actualOuterAllCartesianWeightedRates (fun x=>γ x i j) 0 actualOuterPureWeight)
    (as:ContDiffOn ℝ ∞ (fun z=>γ z 0 0/(l z)^2) (restActualExteriorOpen R))
    (ar:actualOuterAllCartesianWeightedRates (fun z=>γ z 0 0/(l z)^2) 2 actualOuterPureWeight)
    (ss:ContDiffOn ℝ ∞ s (restActualExteriorOpen R))
    (sr:actualOuterAllCartesianWeightedRates s 0 actualOuterPureWeight)
    (ts:∀i,ContDiffOn ℝ ∞ (fun x=>θ x i) (restActualExteriorOpen R) ∧
      actualOuterAllCartesianWeightedRates (fun x=>θ x i) 2 actualOuterLogWeight)
    (ps:∀i,ContDiffOn ℝ ∞ (fun x=>p x i) (restActualExteriorOpen R) ∧
      actualOuterAllCartesianWeightedRates (fun x=>p x i) 2 actualOuterPureWeight)
    (old:∀z:V,R<‖z‖→(1/2:ℝ)≤γ z 0 0 ∧ (1/2:ℝ)≤(γ z).det ∧ 0<l z ∧ l z≤κ*‖z‖):
    let w:=c30rTod5LiteralPhysicalOpticalFactorCorrection γ l s θ p
    ∃ T≥1,ContDiffOn ℝ ∞ w (restActualExteriorOpen T) ∧
      (∀x:V,T<‖x‖→0<1-actualOuterNativePressureNormSquare (γ x) (l x) (s x) (θ x) (p x)) ∧
      ∀n:ℕ,∃C≥0,∀x:V,T<‖x‖→‖iteratedFDeriv ℝ n w x‖≤C*‖x‖^(-(1:ℝ)-(n:ℝ)):=by
  intro w
  let e:=c30rTod5OpticalAnnularAmplitude
  let pF:=c30rTod5LiteralMeasuredOpticalAnnularPrimitive γ (fun z=>γ z 0 0/(l z)^2) s θ p
  obtain ⟨T,hT,PJ⟩:=c30rTod5_the_literal_optical_packet_with_its_measured_graph_slope_has_all_jets_on_one_fixed_true_annulus
    γ (fun z=>γ z 0 0/(l z)^2) s θ p R gs as ar ss sr ts ps
  have T1:1≤T:=(le_max_left _ _).trans hT
  have TR:2*R≤T:=(le_max_right _ _).trans hT
  have ep(x:V)(hx:T<‖x‖):0<e x:=Real.rpow_pos_of_pos (zero_lt_one.trans (T1.trans_lt hx)) _
  have e2(x:V)(hp:0<‖x‖):(e x)^2=(‖x‖)⁻¹:=
    c30rTod5_the_original_half_order_amplitude_square_is_the_true_inverse_cartesian_radius x hp
  have far(A:ℝ)(ha:1≤A):∃ J, ∀x:V,J<‖x‖→(e x)^2*A≤1/2:=by
    refine ⟨2*A,fun x hx=>?_⟩
    have hp:0<‖x‖:=(by linarith only [ha] : (0:ℝ)<2*A).trans hx
    rw [e2 x hp,mul_comm,←div_eq_mul_inv,div_le_iff₀ hp]
    linarith only [hx]
  have ratio(x:V)(hx:T<‖x‖):c30rTod5OpticalAnnularSlopeMultiplier x=(‖x‖/4)/e x:=by
    have rp:0<‖x‖:=zero_lt_one.trans (T1.trans_lt hx)
    apply (eq_div_iff (ep x hx).ne').2
    change (‖x‖^(3/2:ℝ)/4)*‖x‖^(-(1/2):ℝ)=‖x‖/4
    rw [div_mul_eq_mul_div,←Real.rpow_add rp,show (3/2:ℝ)+ -(1/2)=1 by norm_num,Real.rpow_one]
  have field(x y:V)(hx:T<‖x‖)(_hy:y∈ball (0:V) 2):
      let ρ:=‖x‖/4
      let z:=actualGraphOuterDilation x ρ y
      let c:=ρ/e x
      pF x y=(((fun i j=>γ z i j),((ρ^2*(γ z 0 0/(l z)^2),s z),e x)),(c • θ z,c • p z)):=by
    intro ρ z c
    have h:=c30rTod5_the_literal_measured_optical_annular_primitive_has_exactly_its_original_six_slots
      γ (fun z=>γ z 0 0/(l z)^2) s θ p x y
    dsimp only at h
    rw [ratio x hx] at h
    exact h
  obtain ⟨T',TT',ws,positive,scaled⟩:=
    c30rTod5_the_same_positive_annular_amplitude_returns_every_true_interior_jet_to_the_original_optical_correction
      γ l s θ p e pF R T κ T1 TR kp old ep far field PJ
  have T'1:1≤T':=T1.trans TT'
  refine ⟨T',T'1,ws,positive,
    c30rTod5_the_actual_rough_or_Newton_height_on_the_same_affine_annuli_returns_its_every_order_cartesian_rate
      w T' T' 1 le_rfl T'1 ws (fun n=>?_ )⟩
  obtain ⟨C,C0,pay⟩:=scaled n
  refine ⟨C,C0,fun x hx=>?_⟩
  have rp:0<‖x‖:=zero_lt_one.trans (T'1.trans_lt hx)
  have eback:(e x)^2=‖x‖^(-(1:ℝ)):=by rw [e2 x rp,Real.rpow_neg rp.le,Real.rpow_one]
  exact (pay x hx).trans_eq (congrArg (fun q:ℝ=>C*q) eback)

#print axioms c30rTod5_the_same_actual_harmonic_graph_and_original_optical_coefficients_pay_their_full_Lorentz_factor_remainder
end
end EMClassification.Tod4
