import integration_tod3.PairedFluxActualVector
import integration_tod3.PairedFluxFourRows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! C30R L4700–4757. Attach the previous scalar, trace-free and
actual-vector estimates to one point of the one horizontal section. -/
namespace EMClassification.Tod3.PairedGeometry

open EMClassification.PairedFlux

noncomputable section

theorem collected_mixed_weights {δ u x D b₂ X₂ : ℝ}
    (hu : 0≤u) (dp : 0<D) (de : D=dAtThreshold δ (u/2) x) :
    let J := 1+u
    let μ := u/J
    let At := 1+(4/5)*x
    (4*X₂/3+u+μ*(b₂+x*X₂)+(J/D)*(b₂*(1+x-μ*At)^2+x*X₂*(1-2*(1-δ)+μ*At)^2)) =
      u+4*X₂/3+b₂*(1+Ib δ u x/D)+X₂*IX δ u x/D := by
  dsimp only
  have H₁ := source_collect_Ib δ x u hu
  have H₂ := source_collect_IX δ x u hu
  dsimp only at H₁ H₂
  rw [←de] at H₁ H₂
  rw [←H₁,←H₂]
  have Jp : 1+u ≠ 0 := by linarith
  field_simp [dp.ne',Jp]; ring

theorem actual_mixed_source_margin (S : ActualPairSlot) (K : M3) (X : V3) (b : ℝ)
    (symm : ∀ i j,K i j=K j i) (trace0 : K 0 0+K 1 1+K 2 2=0)
    (K_eq : matrixSq K=S.K₂) (W_eq : sq3 X+b^2=S.W₀) :
    S.δ^2 * sq3 (sourceV S K X b) ≤ (capitalT S.δ (S.σ^2)-1/48)*(S.H S.t) := by
  obtain ⟨ap,sa,ar⟩ := S.alpha_fits
  have s0 : 0≤S.σ := mul_nonneg S.lapse_nonneg S.δ_pos.le
  have r1 : S.ρ≤1 := by unfold ActualPairSlot.ρ; linarith only [S.δ_pos]
  have r0 : 0≤S.ρ := ap.le.trans ar
  have t1 : S.t≤1 := by
    have s := sa.trans (ar.trans r1)
    unfold ActualPairSlot.t
    linarith only [s]
  have tα : 1-S.α=(1+S.ℓ)*S.δ := by
    have r := S.rho_from_mass
    unfold ActualPairSlot.α ActualPairSlot.ρ at *
    nlinarith only [r]
  have u₂ : S.u≤2 := by
    have I := S.half_charge_small.2
    unfold ActualPairSlot.ℓ at I
    linarith
  have ur : S.u*S.δ≤2*(1-S.δ) := by
    have r := S.rho_from_mass
    have p := mul_nonneg S.m_pos.le S.δ_pos.le
    unfold ActualPairSlot.ρ ActualPairSlot.ℓ at r
    nlinarith only [r,p]
  let J : ℝ := 1+S.u
  let x : ℝ := S.σ^2
  let D : ℝ := Dz S.r S.δ S.σ S.t
  let A : ℝ := Az S.σ S.t
  let μ : ℝ := S.u/J
  let Q' : V3 := S.Q₀-(S.r*A/J) • S.C
  let η : ℝ := 1+x-μ*A
  let ζ : ℝ := 1-2*S.ρ+μ*A
  have jj : 0<J := by dsimp [J]; linarith [S.u_nonneg]
  have d0 : 0<D := S.same_fields_last_square_positive (le_refl _) t1
  have de : D=dAtThreshold S.δ (S.u/2) x := by
    dsimp [D,x,Dz,Az,ActualPairSlot.t,dAtThreshold]
    rw [S.r_sq]
    ring
  have Aeq : A=1+(4/5)*x := by dsimp [A,Az,x,ActualPairSlot.t]; ring
  have vh : sourceV S K X b = shiftedVector K X S.P Q' S.C S.r b S.σ η ζ := by
    obtain ⟨_,p,_⟩ := physical_slot_scaled_fields S
    unfold sourceV shiftedVector
    rw [p]
    dsimp [Q',η,ζ,μ,x]
    rw [←S.r_sq]
    funext i
    fin_cases i <;> simp [cross3,Pi.smul_apply,Pi.sub_apply,Matrix.vecHead,Matrix.vecTail,smul_eq_mul] <;>
      (field_simp [jj.ne']; ring)
  have Hrows : S.H S.t =
      matrixSq K/2+sq3 S.P+J*sq3 Q'+(D/J)*sq3 S.C := by
    rw [K_eq,S.same_fields_diagonal]
    dsimp [J,D,A,Q']
    rw [S.r_sq]
  have H0 : 0≤S.H S.t := by
    rw [Hrows]
    exact add_nonneg (add_nonneg (add_nonneg (div_nonneg (matrixSq_nonneg _) (by norm_num))
      (norm_sq3_nonneg _)) (mul_nonneg jj.le (norm_sq3_nonneg _)))
      (mul_nonneg (div_nonneg d0.le jj.le) (norm_sq3_nonneg _))
  have row := actual_four_weighted_rows K X S.P Q' S.C S.r b S.σ η ζ D symm trace0 d0
  dsimp only at row
  rw [←vh,S.r_sq,←Hrows] at row
  have cv : sq3 (sourceV S K X b) ≤
      S.H S.t*(S.u+4*sq3 X/3+b^2*(1+Ib S.δ S.u x/D)+sq3 X*IX S.δ S.u x/D) := by
    dsimp [η,ζ,μ] at row
    rw [Aeq] at row
    exact row.trans_eq (congrArg (fun w : ℝ => S.H S.t*w)
      (collected_mixed_weights (δ:=S.δ) (x:=x) (b₂:=b^2) (X₂:=sq3 X) S.u_nonneg d0 de))
  have ww : S.δ^2*(b^2+sq3 X)=W1 S.δ x-S.u*S.δ^2 := by
    rw [add_comm (b^2),W_eq,mul_comm]
    exact S.W_exact_scaled
  have dl : 3*(W1 S.δ x-S.u*S.δ^2)/(5*S.δ)≤D := by
    rw [de]
    have z := source_last_square_threshold S.δ_pos S.half_charge_small.1 S.half_charge_small.2
      ap (ar.trans r1) tα (sq_nonneg S.σ) (pow_le_pow_left₀ s0 sa 2)
    have ell : 2*S.ℓ=S.u := by unfold ActualPairSlot.ℓ; ring
    rw [ell] at z
    exact z.le
  exact source_mixed_margin S.δ_pos S.δ_lt S.u_nonneg u₂ (sq_nonneg S.σ)
    (pow_le_pow_left₀ s0 (sa.trans ar) 2) ur H0 (norm_sq3_nonneg _) (sq_nonneg b)
    d0 ww dl cv

#print axioms collected_mixed_weights
#print axioms actual_mixed_source_margin

end
end EMClassification.Tod3.PairedGeometry
