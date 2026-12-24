import TOD4_TOD5_GRAPH_ACTUAL_EACH_COROTATING_STRIP_SMOOTHLY_REGRAPHS_SAME_BOUNDED_HEIGHT_R3
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Set Filter Function
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- On a true fixed-ratio end annulus, the original comparison
height |t| ≤ A(1+x^{-p}), evaluated on the same regraphed event,
gives its actual scaled height z=e t a uniform O(e^{1-p}) bound. -/
theorem actualGraph_real_degenerate_barrier_pays_its_same_scaled_height_on_the_whole_fixed_ratio_annulus
    (A e y c p t : ℝ) (A₀ : 0≤A) (e₀ : 0<e) (e₁ : e≤1)
    (c₀ : 0<c) (cy : c≤y) (p₀ : 0<p)
    (B : |t|≤A*(1+(e*y)^(-p))) :
    |e*t|≤A*(1+c^(-p))*e^(1-p) := by
  have y₀ := c₀.trans_le cy
  have Ty : y^(-p)≤c^(-p) := by
    rw [Real.rpow_neg y₀.le,Real.rpow_neg c₀.le,←one_div,←one_div]
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos c₀ _) (Real.rpow_le_rpow c₀.le cy p₀.le)
  have Te : e≤e^(1-p) := by
    calc
      _=e^(1:ℝ) := (Real.rpow_one _).symm
      _≤_ := Real.rpow_le_rpow_of_exponent_ge e₀ e₁ (by linarith only [p₀])
  have P : e/e^p=e^(1-p) := by rw [Real.rpow_sub e₀,Real.rpow_one]
  have N : e * (e*y)^(-p)=e^(1-p)*y^(-p) := by
    rw [Real.mul_rpow e₀.le y₀.le,Real.rpow_neg e₀.le,←mul_assoc,←div_eq_mul_inv,P]
  rw [abs_mul,abs_of_pos e₀]
  calc
    _≤e*(A*(1+(e*y)^(-p))) := mul_le_mul_of_nonneg_left B e₀.le
    _=A*(e+e*(e*y)^(-p)) := by ring
    _≤A*(e^(1-p)+e^(1-p)*c^(-p)) := by
      rw [N]
      exact mul_le_mul_of_nonneg_left (add_le_add Te
        (mul_le_mul_of_nonneg_left Ty (Real.rpow_nonneg e₀.le _))) A₀
    _=_ := by ring

/-- The whole true physical tube of native angular charts shares
one vanishing height budget for the same original graph. The
number of its local angular receiving rooms is irrelevant. -/
theorem actualGraph_same_original_degenerate_barrier_gives_a_single_vanishing_bound_for_all_scaled_regraph_heights
    {J I X : Type*} (F : Filter J) (e : J→ℝ) (eT : Tendsto e F (𝓝 0))
    (y t z : J→I→X→ℝ) (A c p : ℝ) (A₀ : 0≤A) (c₀ : 0<c) (p₀ : 0<p) (p₁ : p<1)
    (h : ∀ᶠ j in F,0<e j∧e j≤1∧∀ i x,
      c≤y j i x∧|t j i x|≤A*(1+(e j*y j i x)^(-p))∧z j i x=e j*t j i x) :
    ∃ b : J→ℝ,Tendsto b F (𝓝 0)∧∀ᶠ j in F,∀ i x,|z j i x|≤b j := by
  let b := fun j=>A*(1+c^(-p))*(e j)^(1-p)
  have H := ((continuous_id.continuousAt (x:=(0:ℝ))).rpow_const
    (Or.inr (sub_pos.mpr p₁).le)).tendsto.const_mul (A*(1+c^(-p)))
  have bT : Tendsto b F (𝓝 0) := by
    have P : Tendsto b F (𝓝 (A*(1+c^(-p))*(0:ℝ)^(1-p))) := H.comp eT
    rwa [Real.zero_rpow (sub_pos.mpr p₁).ne',mul_zero] at P
  refine ⟨b,bT,h.mono fun j J i x=>?_⟩
  obtain ⟨Y,B,S⟩ := J.2.2 i x
  rw [S]
  exact actualGraph_real_degenerate_barrier_pays_its_same_scaled_height_on_the_whole_fixed_ratio_annulus
    A (e j) (y j i x) c p (t j i x) A₀ J.1 J.2.1 c₀ Y p₀ B

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_real_degenerate_barrier_pays_its_same_scaled_height_on_the_whole_fixed_ratio_annulus
#print axioms EMClassification.Tod4.actualGraph_same_original_degenerate_barrier_gives_a_single_vanishing_bound_for_all_scaled_regraph_heights
