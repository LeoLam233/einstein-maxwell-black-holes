import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-! C30R L5287–5299: if an actual far value has two preimages in
the original Cartesian end, their true images and affine error put
them in the same fixed-radius ball. The actual far-field derivative
estimate then rules out a second preimage. -/
namespace EMClassification.Tod3.Recovery

open Set Metric

noncomputable section

theorem affine_error_fibre_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E ≃ₗᵢ[ℝ] E) (f : E→E) {C : ℝ} {value x : E}
    (hx : f x=value) (err : ‖f x-A x‖≤C) :
    x∈closedBall (A.symm value) C := by
  rw [mem_closedBall,dist_eq_norm,←A.norm_map, map_sub, A.apply_symm_apply,←hx,norm_sub_rev]
  exact err

theorem affine_error_fibre_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E ≃ₗᵢ[ℝ] E) (f : E→E) {B : Set E}
    (lip : LipschitzOnWith (1/2) (fun x=>f x-A x) B)
    {x y : E} (hx : x∈B) (hy : y∈B) (h : f x=f y) : x=y := by
  have L := lip.dist_le_mul x hx y hy
  rw [dist_eq_norm,dist_eq_norm] at L
  change ‖(f x-A x)-(f y-A y)‖≤ _ at L
  have e : (f x-A x)-(f y-A y)=-(A (x-y)) := by rw [h,map_sub]; abel
  rw [e,norm_neg,A.norm_map] at L
  change ‖x-y‖≤(1/2:ℝ)*‖x-y‖ at L
  have n : ‖x-y‖=0 := le_antisymm (by linarith only [L]) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp n)

theorem true_far_developing_fibre {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E ≃ₗᵢ[ℝ] E) (f : E→E) {C : ℝ} {value : E}
    (err : ∀ x, f x=value → ‖f x-A x‖≤C)
    (lip : LipschitzOnWith (1/2) (fun x=>f x-A x) (closedBall (A.symm value) C)) :
    (f ⁻¹' {value}).Subsingleton := by
  intro x hx y hy
  have ex : f x=value := hx
  have ey : f y=value := hy
  exact affine_error_fibre_unique A f lip (affine_error_fibre_ball A f ex (err x ex))
    (affine_error_fibre_ball A f ey (err y ey)) (ex.trans ey.symm)

#print axioms affine_error_fibre_ball
#print axioms affine_error_fibre_unique
#print axioms true_far_developing_fibre

end
end EMClassification.Tod3.Recovery
