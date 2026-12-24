import integration_tod3.PairedFluxGControl
import integration_tod3.PairedFluxPhysicalSides

/-! C30R L4782–4804: the actual switched residual, its 150 gradient
constant, and a charge-curvature lower constituent in both branches. -/
namespace EMClassification.Tod3.PairedGeometry

noncomputable section

def scalarGradError (v : ℝ) (dv F : V3) : ℝ := sq3 ((2:ℝ) • dv-v • F)

def Ractual (S : ActualPairSlot) (E X dt : V3) (b v w : ℝ) (dv dw : V3) : ℝ :=
  let W := v^2+w^2
  let A := v^2-w^2
  if S.t*W≤A then
    scalarGradError v dv (EPlus S E X b)+scalarGradError w dw (negEMinus S E X b)+
      W*S.H (A/W)
  else scalarGradError v dv (commonY S E X b)+scalarGradError w dw (commonY S E X b)+
    W*sourceG S (EStar S E b) dt

theorem sq3_sub_le_two (v w : V3) : sq3 (v-w)≤2*(sq3 v+sq3 w) := by
  have positive := norm_sq3_nonneg (v+w)
  unfold sq3 dot3 at positive ⊢
  simp only [Pi.add_apply,Pi.sub_apply] at positive ⊢
  nlinarith only [positive]

theorem same_actual_R_control (S : ActualPairSlot) (E X dt dv dw : V3) (b v w : ℝ)
    (W : 0<v^2+w^2)
    (hE : sq3 (EStar S E b)≤75*sourceG S (EStar S E b) dt)
    (hH : S.H S.t≤195*sourceG S (EStar S E b) dt) :
    scalarGradError v dv (EPlus S E X b)≤150*Ractual S E X dt b v w dv dw ∧
      (if S.t*(v^2+w^2)≤v^2-w^2 then
        (v^2+w^2)*S.H ((v^2-w^2)/(v^2+w^2))
       else (v^2+w^2)*S.H S.t/195)≤ Ractual S E X dt b v w dv dw := by
  obtain ⟨ap,sa,ar⟩ := S.alpha_fits
  have s0 : 0≤S.σ := mul_nonneg S.lapse_nonneg S.δ_pos.le
  have t0 : 0≤S.t := mul_nonneg (by norm_num) s0
  have t1 : S.t≤1 := by
    have p := sa.trans ar
    unfold ActualPairSlot.t ActualPairSlot.ρ at *
    linarith only [p,S.δ_pos]
  unfold Ractual
  dsimp only
  by_cases h : S.t*(v^2+w^2)≤v^2-w^2
  · simp only [h,ite_true]
    have lo := (le_div_iff₀ W).2 h
    have up : (v^2-w^2)/(v^2+w^2)≤1 := by
      apply (div_le_iff₀ W).2
      linarith only [sq_nonneg w]
    have p := mul_nonneg W.le (original_H_nonneg S lo up)
    have ga := norm_sq3_nonneg ((2:ℝ) • dv-v • EPlus S E X b)
    have gb := norm_sq3_nonneg ((2:ℝ) • dw-w • negEMinus S E X b)
    unfold scalarGradError
    exact ⟨by linarith only [ga,gb,p],by linarith only [ga,gb]⟩
  · simp only [h,ite_false]
    let G := sourceG S (EStar S E b) dt
    let Y := commonY S E X b
    let A := (2:ℝ) • dv-v • Y
    have g0 : 0≤G := by linarith only [hE,norm_sq3_nonneg (EStar S E b)]
    have e : (2:ℝ) • dv-v • EPlus S E X b=A-(v*(1-S.t)) • EStar S E b := by
      unfold A Y EPlus commonY
      funext i
      simp [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring
    have bnd : sq3 ((v*(1-S.t)) • EStar S E b)≤75*((v^2+w^2)*G) := by
      rw [sq3_smul,mul_pow]
      have q : (1-S.t)^2≤1^2 :=
        pow_le_pow_left₀ (sub_nonneg.mpr t1) (by linarith only [t0]) 2
      have q' : (1-S.t)^2*sq3 (EStar S E b)≤75*G := by
        have qq := mul_le_mul_of_nonneg_right q (norm_sq3_nonneg (EStar S E b))
        nlinarith only [qq,hE]
      rw [mul_assoc]
      have l := mul_le_mul_of_nonneg_left q' (sq_nonneg v)
      have r := mul_nonneg (sq_nonneg w) g0
      nlinarith only [l,r]
    have grad := (sq3_sub_le_two A ((v*(1-S.t)) • EStar S E b)).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right bnd (sq3 A)) (by norm_num))
    have grad₂ := norm_sq3_nonneg ((2:ℝ) • dw-w • Y)
    have aN := norm_sq3_nonneg A
    have Wlow := mul_le_mul_of_nonneg_left hH W.le
    unfold scalarGradError
    rw [e]
    change sq3 (A-(v*(1-S.t)) • EStar S E b) ≤ 150*(sq3 A+sq3 ((2:ℝ) • dw-w • Y)+(v^2+w^2)*G) ∧ _
    exact ⟨by linarith only [grad,grad₂,aN],by nlinarith only [Wlow,aN,grad₂]⟩

#print axioms sq3_sub_le_two
#print axioms same_actual_R_control

end
end EMClassification.Tod3.PairedGeometry
