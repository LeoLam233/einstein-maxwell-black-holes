import TOD4_GRAPH_TIMELIKE_HEIGHT_BOUND_R3
import Mathlib.Analysis.Calculus.Deriv.Inv

open Set
namespace EMClassification
noncomputable section

theorem horizon_generator_reciprocal_comparison
    (u du : ℝ → ℝ) (a b C : ℝ) (hab : a ≤ b)
    (hU : ∀ t ∈ Icc a b, 0 < u t)
    (hD : ∀ t ∈ Icc a b, HasDerivAt u (du t) t)
    (h : ∀ t ∈ Ioo a b, du t ≤ C*(u t)^2) :
    (u a)⁻¹-C*(b-a) ≤ (u b)⁻¹ := by
  let w := fun t : ℝ => (u t)⁻¹+C*(t-a)
  have hw (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt w
      (-du t/(u t)^2+C) t := by
    change HasDerivAt (u⁻¹ + fun y => C*(y-a)) (-du t/(u t)^2+C) t
    simpa only [id_eq,sub_zero,one_mul,mul_one] using
      ((hD t ht).inv (hU t ht).ne').add (((hasDerivAt_id t).sub_const a).const_mul C)
  have hC : ContinuousOn w (Icc a b) :=
    fun t ht => (hw t ht).continuousAt.continuousWithinAt
  have hM : MonotoneOn w (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hC
    · intro t ht
      rw [interior_Icc] at ht
      exact (hw t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have htC := Ioo_subset_Icc_self ht
      rw [(hw t htC).deriv]
      have hs := (div_le_iff₀ (sq_pos_of_pos (hU t htC))).mpr (h t ht)
      rw [neg_div]
      linarith only [hs]
  have hAB := hM (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  dsimp [w] at hAB
  linarith

theorem horizon_generator_finite_time_height_cap
    (u du : ℝ → ℝ) (a b C : ℝ) (hab : a ≤ b)
    (hU : ∀ t ∈ Icc a b, 0 < u t)
    (hD : ∀ t ∈ Icc a b, HasDerivAt u (du t) t)
    (h : ∀ t ∈ Ioo a b, du t ≤ C*(u t)^2)
    (hSmall : C*u a*(b-a) ≤ 1/2) : u b ≤ 2*u a := by
  have ha := hU a (left_mem_Icc.mpr hab)
  have hb := hU b (right_mem_Icc.mpr hab)
  have hF := horizon_generator_reciprocal_comparison u du a b C hab hU hD h
  have hhInv : (2*u a)⁻¹ ≤ (u b)⁻¹ := by
    calc
      (2*u a)⁻¹ ≤ (u a)⁻¹-C*(b-a) := by
        have hm : 0 < 2*u a := by positivity
        rw [← one_div,div_le_iff₀ hm]
        have hE : ((u a)⁻¹-C*(b-a))*(2*u a) = 2-2*(C*u a*(b-a)) := by
          field_simp
        rw [hE]
        linarith only [hSmall]
      _ ≤ (u b)⁻¹ := hF
  have hh : 1/(2*u a) ≤ 1/u b := by simpa only [one_div] using hhInv
  simpa only [one_mul] using
    (div_le_div_iff₀ (by positivity : 0 < 2*u a) hb).mp hh

end
end EMClassification
#print axioms EMClassification.horizon_generator_reciprocal_comparison
#print axioms EMClassification.horizon_generator_finite_time_height_cap
