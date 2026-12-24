import integration_tod3.PairedFluxActualMargin
import integration_tod3.PairedFluxDoubleSquare
import Mathlib.Analysis.Real.Sqrt

/-! C30R L4749–4757 with the exact original three-vectors, not the
supremum norm on `Fin 3 → ℝ`. Both conclusions feed a different step
of the subsequent weak scalar identity. -/
namespace EMClassification.Tod3.PairedGeometry

open EMClassification.PairedFlux

noncomputable section

theorem original_H_nonneg (S : ActualPairSlot) {z : ℝ} (ht : S.t≤z) (hz : z≤1) :
    0≤S.H z := by
  have d := S.same_fields_last_square_positive ht hz
  rw [S.same_fields_diagonal]
  exact add_nonneg (add_nonneg (add_nonneg (div_nonneg S.K_nonneg (by norm_num))
    (norm_sq3_nonneg _)) (mul_nonneg (by positivity) (norm_sq3_nonneg _)))
    (mul_nonneg (div_nonneg d.le (by positivity)) (norm_sq3_nonneg _))

theorem actual_sourceG_controls (S : ActualPairSlot) (K : M3) (X E dp dn : V3) (b : ℝ)
    (symm : ∀ i j,K i j=K j i) (trace0 : K 0 0+K 1 1+K 2 2=0)
    (K_eq : matrixSq K=S.K₂) (W_eq : sq3 X+b^2=S.W₀)
    (hp : dp=S.n • E-cross3 X S.magnetic)
    (hn : dn=S.p • E-matrixAt K X-b • S.magnetic-pRaw S.a S.j S.E₁ S.B₁-
        (S.n/2) • cross3 X S.c) :
    let Ecurr := EStar S E b
    let G := sourceG S Ecurr ((4/5*S.δ) • (dn-S.σ • dp))
    sq3 Ecurr≤75*G ∧ S.H S.t≤195*G := by
  dsimp only
  let e := EStar S E b
  let V := sourceV S K X b
  let G := sourceG S e ((4/5*S.δ) • (dn-S.σ • dp))
  change sq3 e≤75*G ∧ S.H S.t≤195*G
  obtain ⟨ap,sa,ar⟩ := S.alpha_fits
  have s0 : 0≤S.σ := mul_nonneg S.lapse_nonneg S.δ_pos.le
  have sx : S.σ^2≤(1-S.δ)^2 := pow_le_pow_left₀ s0 (sa.trans ar) 2
  have t1 : S.t≤1 := by
    have p := sa.trans ar
    unfold ActualPairSlot.t ActualPairSlot.ρ at *
    linarith only [p,S.δ_pos]
  have hpH := original_H_nonneg S le_rfl t1
  have w1 : 0≤W1 S.δ (S.σ^2) := by
    have w := mul_nonneg S.W_nonneg (sq_nonneg S.δ)
    rw [S.W_exact_scaled] at w
    linarith only [w,mul_nonneg S.u_nonneg (sq_nonneg S.δ)]
  have i0 : 0 ≤ EMClassification.PairedFlux.iStar S.δ (S.σ^2) := by
    unfold EMClassification.PairedFlux.iStar
    exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith [S.δ_pos]) (sq_nonneg _))
  have T0 : 1/48≤capitalT S.δ (S.σ^2) := by
    have h := source_uniform_margin S.δ (S.σ^2) S.δ_pos S.δ_lt (sq_nonneg _) sx
    unfold uniformMargin at h
    have pp := mul_nonneg S.δ_pos.le i0
    linarith only [h,w1,pp]
  have Tp := paper_T_upper S.δ (S.σ^2) S.δ_pos.le S.δ_lt.le sx
  let a : ℝ := S.δ*Real.sqrt (sq3 V)
  let b₀ : ℝ := Real.sqrt (sq3 e)
  have aa : a^2=S.δ^2*sq3 V := by
    dsimp [a]
    rw [mul_pow,Real.sq_sqrt (norm_sq3_nonneg _)]
  have bb : b₀^2=sq3 e := Real.sq_sqrt (norm_sq3_nonneg _)
  have hV : a^2≤(capitalT S.δ (S.σ^2)-1/48)*(S.H S.t) := by
    rw [aa]
    exact actual_mixed_source_margin S K X b symm trace0 K_eq W_eq
  have c := dotEuclidean_cauchy V e
  have lower : -Real.sqrt (sq3 V)*b₀≤dot3 V e := by
    have h : (-dot3 V e)^2≤sq3 V*sq3 e := by
      nlinarith only [c]
    have q := Real.le_sqrt_of_sq_le h
    rw [Real.sqrt_mul (norm_sq3_nonneg _)] at q
    change -dot3 V e≤Real.sqrt (sq3 V)*b₀ at q
    linarith only [q]
  have mix : -2*a*((4/5)*b₀)≤2*(4/5)*S.δ*dot3 V e := by
    have p := mul_le_mul_of_nonneg_left lower (show 0≤2*(4/5)*S.δ by linarith [S.δ_pos])
    dsimp [a]
    linarith only [p]
  have Ge : G = S.H S.t+2*(4/5)*S.δ*dot3 V e+(4/5)^2*capitalT S.δ (S.σ^2)*sq3 e := by
    have dt := actual_threshold_field S K X E dp dn b hp hn
    dsimp [G,e,V]
    rw [dt]
    exact actual_sourceG_mixed S _ _
  have g : S.H S.t-2*a*((4/5)*b₀)+capitalT S.δ (S.σ^2)*((4/5)*b₀)^2≤G := by
    rw [Ge, mul_pow,bb]
    linarith only [mix]
  obtain ⟨s,h⟩ := double_square_control_source_constants T0 Tp hpH hV g
  exact ⟨bb ▸ s,h⟩

#print axioms original_H_nonneg
#print axioms actual_sourceG_controls

end
end EMClassification.Tod3.PairedGeometry
