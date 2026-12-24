import TOD2_NORM_MAXWELL_STRESS_R3
import Mathlib.Tactic.Linarith

/-! A bound on the actual normal-frame Maxwell energy controls
every off-diagonal as well as diagonal Einstein slot. -/
namespace EMClassification
open Matrix
open scoped BigOperators
noncomputable section
set_option maxRecDepth 3500
set_option maxHeartbeats 2800000

theorem norm_frame_sign_abs (i : Ix4) : |normFrameSign i|=1 := by
  unfold normFrameSign
  split <;> norm_num

theorem norm_frame_products_from_same_energy (F : Cov2) (x : SpaceTimeModel) {Q : ℝ}
    (square : ∀i j,(F x i j)^2≤Q) (a b c d : Ix4) :
    |F x a b*F x c d|≤Q := by
  rw [abs_mul]
  have Z := sq_nonneg (|F x a b|-|F x c d|)
  rw [show (|F x a b|-|F x c d|)^2=|F x a b|^2+|F x c d|^2-2*(|F x a b| * |F x c d|) from by ring,
    sq_abs,sq_abs] at Z
  nlinarith only [Z,square a b,square c d]

theorem norm_frame_actual_stress_price (F : Cov2) (x : SpaceTimeModel) {Q : ℝ}
    (square : ∀i j,(F x i j)^2≤Q) (i j : Ix4) :
    |emStress normFlatFrame F x i j|≤8*Q := by
  have hQ : 0≤Q := (sq_nonneg (F x 0 0)).trans (square 0 0)
  have g : |normFlatFrame x i j|≤1 := by
    by_cases h : i=j
    · subst j
      simpa [normFlatFrame] using (norm_frame_sign_abs i).le
    · simp [normFlatFrame,h]
  have A : |∑a,normFrameSign a*(F x i a*F x j a)|≤4*Q := calc
    _ ≤ ∑a,|normFrameSign a*(F x i a*F x j a)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑_a:Ix4,Q := Finset.sum_le_sum (fun a _=>by
      rw [abs_mul,norm_frame_sign_abs,one_mul]
      exact norm_frame_products_from_same_energy F x square i a j a)
    _ = _ := by simp
  have B : |∑a,∑b,(normFrameSign a*normFrameSign b)*(F x a b)^2|≤16*Q := calc
    _ ≤ ∑a,|∑b,(normFrameSign a*normFrameSign b)*(F x a b)^2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑a,∑b,|(normFrameSign a*normFrameSign b)*(F x a b)^2| :=
      Finset.sum_le_sum (fun a _=>Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑_a:Ix4,∑_b:Ix4,Q := Finset.sum_le_sum (fun a _=>Finset.sum_le_sum (fun b _=>by
      rw [abs_mul,abs_mul,norm_frame_sign_abs,norm_frame_sign_abs,one_mul,one_mul,
        abs_of_nonneg (sq_nonneg _)]
      exact square a b))
    _ = _ := by simp;ring
  rw [norm_flat_stress_actual_formula]
  refine (abs_sub _ _).trans ?_
  have C : |normFlatFrame x i j/4*(∑a,∑b,(normFrameSign a*normFrameSign b)*(F x a b)^2)|≤4*Q := by
    rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
    have y := div_le_div_of_nonneg_right g (by norm_num : (0:ℝ)≤4)
    exact (mul_le_mul y B (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  linarith only [A,C,hQ]

end
end EMClassification
#print axioms EMClassification.norm_frame_products_from_same_energy
#print axioms EMClassification.norm_frame_actual_stress_price

