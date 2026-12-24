import TOD2_NORM_WEIGHTED_FINITE_AFFINE_JETS_R2
import TOD2_NORM_ACTUAL_ORDINARY_SECOND_PRODUCT_R2

/-! Relative two-jets of products of the actual ordinary coefficient
functions. This differs from a pure product bound: the leading
constant product is subtracted before estimating the zeroth slot. -/
namespace EMClassification
open Set Filter Function
open scoped ContDiff BigOperators Topology
noncomputable section
set_option autoImplicit false
local notation "P" => normActualOrdinaryPartial

theorem norm_actual_relative_two_jet_product
    (f g:SpaceModel→ℝ) (c d:ℝ) (x:SpaceModel) (a b w₀ w₁ w₂:ℝ)
    (a0:0≤a) (b0:0≤b) (w0:0≤w₀) (w01:w₀≤1) (w1:0≤w₁) (w2:0≤w₂)
    (cross:w₁^2≤w₂)
    (F:NormWeightedCartesianJet f c x (a*w₀) (a*w₁) (a*w₂))
    (G:NormWeightedCartesianJet g d x (b*w₀) (b*w₁) (b*w₂)) :
    let C:=a*(|d|+b)+(|c|+a)*b+2*a*b
    NormWeightedCartesianJet (fun y=>f y*g y) (c*d) x (C*w₀) (C*w₁) (C*w₂) := by
  intro C
  have vf : |f x|≤|c|+a := calc
    |f x|≤|f x-c|+|c| := by
      simpa only [sub_add_cancel] using abs_add_le (f x-c) c
    _≤|c|+a := by
      have H: a*w₀≤a := by simpa only [mul_one] using mul_le_mul_of_nonneg_left w01 a0
      linarith only [F.value,H]
  have vg : |g x|≤|d|+b := calc
    |g x|≤|g x-d|+|d| := by
      simpa only [sub_add_cancel] using abs_add_le (g x-d) d
    _≤|d|+b := by
      have H: b*w₀≤b := by simpa only [mul_one] using mul_le_mul_of_nonneg_left w01 b0
      linarith only [G.value,H]
  have K : 0≤2*a*b := by positivity
  refine ⟨F.reg.mul G.reg,?_,?_,?_⟩
  · rw [show f x*g x-c*d=(f x-c)*g x+c*(g x-d) by ring]
    calc
      _≤|(f x-c)*g x|+|c*(g x-d)| := abs_add_le _ _
      _≤a*w₀*(|d|+b)+|c| *(b*w₀) := by
        simp only [abs_mul]
        exact add_le_add (mul_le_mul F.value vg (abs_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_left G.value (abs_nonneg _))
      _≤_ := by
        unfold C
        nlinarith only [mul_nonneg (mul_nonneg a0 b0) w0,mul_nonneg K w0]
  · intro i
    rw [norm_actual_ordinary_partial_mul f g x _ (F.reg.differentiableAt (by norm_num))
      (G.reg.differentiableAt (by norm_num))]
    calc
      _≤|P f (endUnitAxis i) x*g x|+|f x*P g (endUnitAxis i) x| := abs_add_le _ _
      _≤a*w₁*(|d|+b)+(|c|+a)*(b*w₁) := by
        simp only [abs_mul]
        exact add_le_add (mul_le_mul (F.first i) vg (abs_nonneg _) (by positivity))
          (mul_le_mul vf (G.first i) (abs_nonneg _) (by positivity))
      _≤_ := by unfold C;nlinarith only [mul_nonneg K w1]
  · intro i j
    rw [norm_actual_ordinary_second_partial_mul f g x _ _ F.reg G.reg]
    let u:=endUnitAxis i
    let v:=endUnitAxis j
    have M (i j:Ix3) : |P f (endUnitAxis i) x*P g (endUnitAxis j) x|≤a*b*w₂ := by
      rw [abs_mul]
      calc
        _≤(a*w₁)*(b*w₁) := mul_le_mul (F.first i) (G.first j) (abs_nonneg _) (by positivity)
        _=a*b*w₁^2 := by ring
        _≤_ := mul_le_mul_of_nonneg_left cross (mul_nonneg a0 b0)
    have H₁ : |P (P f u) v x*g x|≤a*w₂*(|d|+b) := by
      rw [abs_mul]
      exact mul_le_mul (F.second i j) vg (abs_nonneg _) (by positivity)
    have H₄ : |f x*P (P g u) v x|≤(|c|+a)*(b*w₂) := by
      rw [abs_mul]
      exact mul_le_mul vf (G.second i j) (abs_nonneg _) (by positivity)
    calc
      _≤|(P (P f u) v x*g x+P f u x*P g v x)+P f v x*P g u x|+
          |f x*P (P g u) v x| := abs_add_le _ _
      _≤(|P (P f u) v x*g x+P f u x*P g v x|+|P f v x*P g u x|)+
          |f x*P (P g u) v x| := add_le_add (abs_add_le _ _) le_rfl
      _≤((|P (P f u) v x*g x|+|P f u x*P g v x|)+|P f v x*P g u x|)+
          |f x*P (P g u) v x| := add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
      _≤a*w₂*(|d|+b)+a*b*w₂+a*b*w₂+(|c|+a)*(b*w₂) := add_le_add (add_le_add (add_le_add H₁ (M i j)) (M j i)) H₄
      _=_ := by unfold C;ring

end
end EMClassification
#print axioms EMClassification.norm_actual_relative_two_jet_product
