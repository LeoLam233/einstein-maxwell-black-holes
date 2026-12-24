import TOD4_SCHAUDER_ACTUAL_NEWTON_HOLDER_OPERATOR
import TOD4_SCHAUDER_ACTUAL_HESSIAN_FULL_TRACE_L2_R2
import TOD4_SCHAUDER_NEWTON_ACTUAL_ENERGY_TRANSFER_R2

/-! Every fixed smooth compact cutoff and its genuine directional
derivatives act on the full Cα norm, with one finite constant
chosen before the spatial radius shrinks. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraph_smooth_compact_Holder_price
    (f : SpaceModel→ℝ) (c : ContDiff ℝ 1 f) (k : HasCompactSupport f)
    (α : ℝ) (hα : 0<α) (hα₁ : α≤1) :
    ∃ C≥0,actualNewtonScalarHolderBound α C f := by
  obtain ⟨B,hB,b⟩ := actualGraph_compact_smooth_real_bound f c.continuous k
  obtain ⟨L,hL⟩ := graphActual_compactSmooth_global_lipschitz f c k
  let C := max (L:ℝ) (2*B)
  have hC : 0≤C := L.coe_nonneg.trans (le_max_left _ _)
  refine ⟨C,hC,fun x=>(b x).trans (by
    have E : B≤2*B := by linarith only [hB]
    exact E.trans (le_max_right _ _)),?_⟩
  intro x y
  let s := ‖x-y‖
  have s₀ : 0≤s := norm_nonneg _
  have sα : 0≤s^α := Real.rpow_nonneg s₀ _
  by_cases hx : s≤1
  · have A := hL.dist_le_mul x y
    rw [Real.dist_eq,dist_eq_norm] at A
    have E : s≤s^α := by
      by_cases hz : s=0
      · rw [hz,Real.zero_rpow hα.ne']
      · have F := Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne s₀ (Ne.symm hz)) hx hα₁
        simpa only [Real.rpow_one] using F
    refine A.trans ?_
    exact (mul_le_mul_of_nonneg_left E L.coe_nonneg).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) sα)
  · have E : 1≤s^α := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow (by norm_num : (0:ℝ)≤1) (lt_of_not_ge hx).le hα.le
    have Y := (abs_sub (f x) (f y)).trans (add_le_add (b x) (b y))
    exact Y.trans (calc
      B+B = 2*B := by ring
      _ ≤ C := le_max_right _ _
      _ = C*1 := by rw [mul_one]
      _ ≤ C*s^α := mul_le_mul_of_nonneg_left E hC)

theorem actualGraph_same_cutoff_three_differential_prices
    (χ : SpaceModel→ℝ) (c : ContDiff ℝ ∞ χ) (k : HasCompactSupport χ)
    (α : ℝ) (hα : 0<α) (hα₁ : α≤1) :
    (∃ C≥0,actualNewtonScalarHolderBound α C χ) ∧
    (∀ i : Ix3,∃ C≥0,actualNewtonScalarHolderBound α C (graphDir (endUnitAxis i) χ)) ∧
    ∀ i j : Ix3,∃ C≥0,actualNewtonScalarHolderBound α C (graphCoreHessian χ · i j) := by
  exact ⟨actualGraph_smooth_compact_Holder_price χ (c.of_le (by simp)) k α hα hα₁,
    fun i=>actualGraph_smooth_compact_Holder_price _ ((graphDir_smooth χ _ c).of_le (by simp))
      (graphDir_compact χ _ k) α hα hα₁,
    fun i j=>actualGraph_smooth_compact_Holder_price _ ((graphCoreHessian_smooth χ c i j).of_le (by simp))
      (graphCoreHessian_compact χ k i j) α hα hα₁⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_smooth_compact_Holder_price
#print axioms EMClassification.Tod4.actualGraph_same_cutoff_three_differential_prices
