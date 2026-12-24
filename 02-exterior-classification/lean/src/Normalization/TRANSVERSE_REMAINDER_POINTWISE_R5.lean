import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! C30R L549–556: the pointwise cost of the full mixed twist
remainder, with the Maxwell source at the single-ε order and
all coefficient errors at the two-ε order. The |A| here is
actually paid with 1/R, without losing powers of the radius. -/
namespace EMClassification
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1200000

theorem norm_scaled_abs_product (R a b c : ℝ)
    (h : R*|a|≤c) :
    R*|a*b|≤c*|b| := by
  rw [abs_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg b)

theorem norm_scaled_abs_add (R a b : ℝ) (hR : 0 ≤ R) :
    R*|a+b|≤R*|a|+R*|b| := by
  exact (mul_le_mul_of_nonneg_left (abs_add_le a b) hR).trans_eq (mul_add _ _ _)

theorem norm_scaled_abs_sub (R a b : ℝ) (hR : 0 ≤ R) :
    R*|a-b|≤R*|a|+R*|b| := by
  simpa [sub_eq_add_neg] using norm_scaled_abs_add R a (-b) hR

theorem norm_mixed_twist_remainder_pointwise
    (R K κ ε D Dw G Gw f l lw source X : ℝ) (A Aw U C Cw : Fin 2→ℝ) (i : Fin 2)
    (hR : 0<R) (hK : 1≤K) (hκ : 0≤κ)
    (hA : ∀j,|A j|≤K) (hAw : ∀j,R*|Aw j|≤K*κ)
    (hC : ∀j,|C j|≤K) (hCw : ∀j,R*|Cw j|≤K*κ)
    (hDw : R^2*|Dw|≤K*κ) (hGw : R^2*|Gw|≤K*κ)
    (hl : R*|l|≤K*κ) (hlw : R^2*|lw|≤K*κ)
    (hs : R*|source|≤K*ε*X) :
    let rem := Aw i*D+A i*Dw+
        (∑j,Cw j*(U j-A j*G))-(∑j,C j*(Aw j*G+A j*Gw))+
        G*l+f*lw-source
    let H := |D|+(|A 0|/R+|A 1|/R)+(|U 0|+|U 1|)+|G|+|f|/R
    R*|rem|≤ 12*(K*K*κ)*H+K*ε*X := by
  intro rem H
  have hK₀ : 0≤K := by linarith
  have kκ : 0≤K*κ := mul_nonneg hK₀ hκ
  let L := K*K*κ
  have hL : 0≤L := mul_nonneg (mul_nonneg hK₀ hK₀) hκ
  have hkL : K*κ≤L := by
    calc
      K*κ = 1*(K*κ) := (one_mul _).symm
      _ ≤ K*(K*κ) := mul_le_mul_of_nonneg_right hK kκ
      _ = L := by dsimp [L]; ring
  have Hn : 0≤H := by
    dsimp [H]
    positivity
  have a₀ : 0≤|A 0|/R := div_nonneg (abs_nonneg _) hR.le
  have a₁ : 0≤|A 1|/R := div_nonneg (abs_nonneg _) hR.le
  have u₀ : 0≤|U 0| := abs_nonneg _
  have u₁ : 0≤|U 1| := abs_nonneg _
  have d₀ : 0≤|D| := abs_nonneg _
  have g₀ : 0≤|G| := abs_nonneg _
  have f₀ : 0≤|f|/R := div_nonneg (abs_nonneg _) hR.le
  have hd : |D|≤H := by dsimp [H]; linarith
  have ha (j : Fin 2) : |A j|/R≤H := by
    fin_cases j <;> dsimp [H] <;> linarith only [a₀,a₁,u₀,u₁,d₀,g₀,f₀]
  have hu (j : Fin 2) : |U j|≤H := by
    fin_cases j <;> dsimp [H] <;> linarith only [a₀,a₁,u₀,u₁,d₀,g₀,f₀]
  have hg : |G|≤H := by dsimp [H]; linarith
  have hf : |f|/R≤H := by dsimp [H]; linarith
  have unit (u : ℝ) (h₀ : 0≤u) (h₁ : u≤H) : K*κ*u≤L*H :=
    mul_le_mul hkL h₁ h₀ hL
  have first : R*|Aw i*D|≤L*H :=
    (norm_scaled_abs_product R _ _ _ (hAw i)).trans (unit _ (abs_nonneg _) hd)
  have secondAux (a b : ℝ) (hb : R^2*|b|≤K*κ) :
      R*|a*b|≤(K*κ)*(|a|/R) := by
    calc
      R*|a*b| = (R^2*|b|)*(|a|/R) := by
        rw [abs_mul]; field_simp [hR.ne']
      _≤(K*κ)*(|a|/R) := mul_le_mul_of_nonneg_right hb (div_nonneg (abs_nonneg _) hR.le)
  have second : R*|A i*Dw|≤L*H :=
    (secondAux _ _ hDw).trans (unit _ (div_nonneg (abs_nonneg _) hR.le) (ha i))
  have third (j : Fin 2) : R*|Cw j*(U j-A j*G)|≤2*(L*H) := by
    have q₀ : K*κ*|U j|≤L*H := unit _ (abs_nonneg _) (hu j)
    have q₁ : K*κ*|A j*G|≤L*H := by
      rw [abs_mul]
      calc
        K*κ*(|A j| * |G|) ≤ K*κ*(K*H) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hA j) hg (abs_nonneg _) hK₀) kκ
        _ = L*H := by dsimp [L]; ring
    calc
      R*|Cw j*(U j-A j*G)|≤K*κ*|U j-A j*G| :=
        norm_scaled_abs_product R _ _ _ (hCw j)
      _≤K*κ*|U j|+K*κ*|A j*G| := norm_scaled_abs_sub _ _ _ kκ
      _≤2*(L*H) := by linarith only [q₀,q₁]
  have fourth (j : Fin 2) : R*|C j*(Aw j*G+A j*Gw)|≤2*(L*H) := by
    -- Keep the factor K outside both raw derivative terms; that
    -- is what avoids an unnecessary cubic coefficient.
    have q₀ : R*|Aw j*G|≤K*κ*H := (norm_scaled_abs_product R _ _ _ (hAw j)).trans
      (mul_le_mul_of_nonneg_left hg kκ)
    have q₁ : R*|A j*Gw|≤K*κ*H := (secondAux _ _ hGw).trans
      (mul_le_mul_of_nonneg_left (ha j) kκ)
    have q₂ : R*|Aw j*G+A j*Gw|≤2*(K*κ*H) :=
      (norm_scaled_abs_add _ _ _ hR.le).trans (by linarith only [q₀,q₁])
    calc
      R*|C j*(Aw j*G+A j*Gw)| = |C j| * (R*|Aw j*G+A j*Gw|) := by
        rw [abs_mul]; ring
      _≤K*(2*(K*κ*H)) := mul_le_mul (hC j) q₂
        (mul_nonneg hR.le (abs_nonneg _)) hK₀
      _=2*(L*H) := by dsimp [L]; ring
  have fifth : R*|G*l|≤L*H := by
    rw [mul_comm G l]
    exact (norm_scaled_abs_product R _ _ _ hl).trans (unit _ (abs_nonneg _) hg)
  have sixth : R*|f*lw|≤L*H :=
    (secondAux _ _ hlw).trans (unit _ (div_nonneg (abs_nonneg _) hR.le) hf)
  have tri (a b : ℝ) : R*|a+b|≤R*|a|+R*|b| := norm_scaled_abs_add _ _ _ hR.le
  have sub (a b : ℝ) : R*|a-b|≤R*|a|+R*|b| := norm_scaled_abs_sub _ _ _ hR.le
  let a := Aw i*D
  let b := A i*Dw
  let c := ∑j,Cw j*(U j-A j*G)
  let d := ∑j,C j*(Aw j*G+A j*Gw)
  let e := G*l
  let f' := f*lw
  change R*|a|≤L*H at first
  change R*|b|≤L*H at second
  change R*|e|≤L*H at fifth
  change R*|f'|≤L*H at sixth
  have hc : R*|c|≤4*(L*H) := by
    unfold c
    rw [Fin.sum_univ_two]
    exact (tri _ _).trans (by linarith only [third 0,third 1])
  have hd' : R*|d|≤4*(L*H) := by
    unfold d
    rw [Fin.sum_univ_two]
    exact (tri _ _).trans (by linarith only [fourth 0,fourth 1])
  have h₁ : R*|a+b|≤2*(L*H) := (tri _ _).trans (by linarith only [first,second])
  have h₂ : R*|a+b+c|≤6*(L*H) := (tri _ _).trans (by linarith only [h₁,hc])
  have h₃ : R*|a+b+c-d|≤10*(L*H) := (sub _ _).trans (by linarith only [h₂,hd'])
  have h₄ : R*|a+b+c-d+e|≤11*(L*H) := (tri _ _).trans
    (by linarith only [h₃,fifth])
  have h₅ : R*|a+b+c-d+e+f'|≤12*(L*H) := (tri _ _).trans
    (by linarith only [h₄,sixth])
  exact (sub _ _).trans (by linarith only [h₅,hs])

end
end EMClassification
#print axioms EMClassification.norm_mixed_twist_remainder_pointwise

