import TOD2_NORM_PHYSICAL_TRANSVERSE_FRAME_GRAM_R4
import TOD2_NORM_TRANSVERSE_GRAM_SMOOTH_JETS_R3
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Real Gram entry on the actual b-kernel; estimates are
uniform in the point and use no separately chosen frame. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped Matrix BigOperators
noncomputable section
set_option maxRecDepth 4350
set_option maxHeartbeats 2900000

theorem norm_actual_transverse_Gram_entry_exact
    (h : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3→ℝ) (i j : Fin 2) :
    let q : Fin 2→ℝ := fun a=>b a.castSucc/b (2:Fin 3)
    normTransverseActualSpatialGram h b i j=
      h i.castSucc j.castSucc-q i*h 2 j.castSucc-q j*h i.castSucc 2+q i*q j*h 2 2 := by
  intro q
  fin_cases i <;> fin_cases j <;>
    simp [normTransverseActualSpatialGram,normTransverseActualHorizontal,
      dotProduct, Matrix.mulVec,Fin.sum_univ_succ,q] <;> ring

theorem norm_actual_transverse_Gram_price_from_same_b_h
    (h : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3→ℝ)
    (ε : ℝ) (e0 : 0≤ε) (e1 : ε≤1)
    (hH : ∀i j:Fin 3,|h i j-(if i=j then (1:ℝ) else 0)|≤ε)
    (hQ : ∀i:Fin 2,|b i.castSucc/b (2:Fin 3)|≤ε)
    (i j : Fin 2) :
    |normTransverseActualSpatialGram h b i j-(if i=j then (1:ℝ) else 0)|≤5*ε := by
  let q : Fin 2→ℝ := fun a=>b a.castSucc/b (2:Fin 3)
  have hi : i.castSucc≠(2:Fin 3) := by fin_cases i <;> decide
  have hj : (2:Fin 3)≠j.castSucc := by fin_cases j <;> decide
  have zx : |h 2 j.castSucc|≤ε := by simpa only [hj,ite_false,sub_zero] using hH 2 j.castSucc
  have xz : |h i.castSucc 2|≤ε := by simpa only [hi,ite_false,sub_zero] using hH i.castSucc 2
  have zz : |h 2 2|≤1+ε := by
    have zz' := hH (2:Fin 3) 2
    simp at zz'
    calc
      |h 2 2|=|h 2 2-1+1| := by rw [sub_add_cancel]
      _≤|h 2 2-1|+|(1:ℝ)| := abs_add_le _ _
      _≤_ := by rw [abs_one];linarith only [zz']
  have iz : (if i.castSucc=j.castSucc then (1:ℝ) else 0)=(if i=j then 1 else 0) := by
    simp
  have hz : |h i.castSucc j.castSucc-(if i=j then (1:ℝ) else 0)|≤ε := by
    simpa only [iz] using hH i.castSucc j.castSucc
  have A : |q i*h 2 j.castSucc|≤ε := by
    rw [abs_mul]
    exact (mul_le_mul (hQ i) zx (abs_nonneg _) e0).trans
      (by nlinarith only [mul_nonneg e0 (sub_nonneg.mpr e1)])
  have B : |q j*h i.castSucc 2|≤ε := by
    rw [abs_mul]
    exact (mul_le_mul (hQ j) xz (abs_nonneg _) e0).trans
      (by nlinarith only [mul_nonneg e0 (sub_nonneg.mpr e1)])
  have C : |q i*q j*h 2 2|≤2*ε := by
    have r : |q i| * |q j|≤ε :=
      (mul_le_mul (hQ i) (hQ j) (abs_nonneg _) e0).trans
        (by nlinarith only [mul_nonneg e0 (sub_nonneg.mpr e1)])
    rw [abs_mul,abs_mul]
    have zz₂ : |h 2 2|≤(2:ℝ) := zz.trans (by linarith only [e1])
    exact (mul_le_mul r zz₂ (abs_nonneg _) e0).trans_eq (by ring)
  rw [norm_actual_transverse_Gram_entry_exact]
  change |h i.castSucc j.castSucc-q i*h 2 j.castSucc-q j*h i.castSucc 2+q i*q j*h 2 2-
    (if i=j then 1 else 0)|≤_
  have e : h i.castSucc j.castSucc-q i*h 2 j.castSucc-q j*h i.castSucc 2+q i*q j*h 2 2-
      (if i=j then 1 else 0)=(h i.castSucc j.castSucc-(if i=j then 1 else 0))-
      q i*h 2 j.castSucc-q j*h i.castSucc 2+q i*q j*h 2 2 := by ring
  rw [e]
  have z := abs_add_le ((h i.castSucc j.castSucc-(if i=j then 1 else 0))-
      q i*h 2 j.castSucc-q j*h i.castSucc 2) (q i*q j*h 2 2)
  have x := abs_add_le ((h i.castSucc j.castSucc-(if i=j then 1 else 0))-
      q i*h 2 j.castSucc) (-(q j*h i.castSucc 2))
  have y := abs_add_le (h i.castSucc j.castSucc-(if i=j then 1 else 0)) (-(q i*h 2 j.castSucc))
  rw [←sub_eq_add_neg,abs_neg] at x y
  linarith only [z,x,y,hz,A,B,C]

end
end EMClassification
#print axioms EMClassification.norm_actual_transverse_Gram_entry_exact
#print axioms EMClassification.norm_actual_transverse_Gram_price_from_same_b_h
