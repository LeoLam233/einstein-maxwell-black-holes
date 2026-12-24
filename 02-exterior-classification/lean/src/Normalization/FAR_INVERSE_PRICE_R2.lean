import TOD2_NORM_AF_INVERSE_DERIV_R2
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! Quantitative far inverse and multiplication weights, from the
actual derivative -h⁻¹(dh)h⁻¹. The price is at ordinary order one,
and applying it in Γ′ keeps the original r^(-2-α) order. -/
namespace EMClassification
open Matrix Set Filter Function
open scoped Matrix BigOperators ContDiff Topology Manifold
noncomputable section
set_option maxRecDepth 3900
set_option maxHeartbeats 3700000
local notation "E" => SpaceModel

theorem norm_original_far_derivative_inverse_price
    (h : SpatialCov2) (O : Set E) (ho : IsOpen O)
    (reg : ∀a b,ContDiffOn ℝ ∞ (fun y=>h y a b) O)
    (inv : ∀y∈O,IsUnit (h y).det)
    (x V : E) (hx : x∈O) (i j : Ix3) (C : ℝ)
    (base : ∀a b,|((h x)⁻¹) a b|≤2)
    (d : ∀a b,|fderiv ℝ (fun y=>h y a b) x V|≤C) :
    |fderiv ℝ (fun y=>((h y)⁻¹) i j) x V|≤36*C := by
  have Q := congrFun (congrFun (norm_original_spatial_inverse_directional h O ho reg inv x V hx) i) j
  rw [Q,Matrix.neg_apply,abs_neg]
  change |∑k,(∑l,((h x)⁻¹) i l*(fderiv ℝ (fun y=>h y l k) x V))*((h x)⁻¹) k j|≤36*C
  simp_rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑k,∑l,|((h x)⁻¹) i l*(fderiv ℝ (fun y=>h y l k) x V)*((h x)⁻¹) k j| :=
      Finset.sum_le_sum (fun k _=>Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑_k:Ix3,∑_l:Ix3,4*C := by
      apply Finset.sum_le_sum
      intro k _
      apply Finset.sum_le_sum
      intro l _
      rw [abs_mul,abs_mul]
      exact (mul_le_mul (mul_le_mul (base i l) (d l k) (abs_nonneg _) (by norm_num))
        (base k j) (abs_nonneg _) (by have z := (abs_nonneg _).trans (d l k); positivity)).trans_eq (by ring)
    _ = 36*C := by norm_num; ring

theorem norm_original_AF_power_products (r α : ℝ) (hr : 1≤r) (ha : 0<α) :
    let w := r^(-1-α:ℝ)
    let v := r^(-2-α:ℝ)
    0≤w ∧ 0≤v ∧ w^2≤v := by
  dsimp only
  have p := zero_lt_one.trans_le hr
  refine ⟨Real.rpow_nonneg p.le _,Real.rpow_nonneg p.le _,?_⟩
  rw [pow_two,←Real.rpow_add p]
  exact Real.rpow_le_rpow_of_exponent_le hr (by linarith only [ha])

end
end EMClassification
#print axioms EMClassification.norm_original_far_derivative_inverse_price
#print axioms EMClassification.norm_original_AF_power_products

