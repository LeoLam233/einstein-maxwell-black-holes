import TOD6_OTHER_END_ACTUAL_NATIVE_PROJECTED_DISK_FROM_LOCAL_ROOMS_R5

open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section
variable {X : Type*} [TopologicalSpace X]
variable {Y V : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V]

/-- Same-label local inverse comparison of the physical spatial point
and same scalar pressure supplies the per-path slope receipts needed
for the fixed disk. The path is not assumed differentiable at switches. -/
theorem other_end_actual_local_projected_comparison_pays_both_disk_path_prices
    (π : X → Y) (g : X → V) (f : X → ℝ) (Z : Set X) (L C : ℝ)
    (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hLocal : ∀ q ∈ Z, ∃ U ∈ 𝓝 q,
      ∀ a b, a ∈ U ∩ Z → b ∈ U ∩ Z →
        dist (g a) (g b) ≤ L * dist (π a) (π b) ∧
        dist (f a) (f b) ≤ C * dist (π a) (π b))
    (x y : Y) (r : ℝ) (hy : y ∈ ball x r)
    (b : ℝ) (F : ℝ → X) (hF : ContinuousOn F (Ico 0 b)) (hMap : MapsTo F (Ico 0 b) Z)
    (hRead : ∀ t ∈ Ico 0 b, π (F t) = x+t • (y-x)) :
    (∀ t ∈ Ico 0 b, ∃ ε > 0, ∀ s ∈ Ico 0 b,
        |s-t| < ε → dist (g (F s)) (g (F t)) ≤ (L*r)*|s-t|) ∧
    (∀ t ∈ Ico 0 b, ∃ ε > 0, ∀ s ∈ Ico 0 b,
        |s-t| < ε → dist (f (F s)) (f (F t)) ≤ (C*r)*|s-t|) := by
  have slope (s t : ℝ) (hs : s ∈ Ico 0 b) (ht : t ∈ Ico 0 b) :
      dist (π (F s)) (π (F t)) ≤ r*|s-t| := by
    rw [hRead s hs,hRead t ht,dist_eq_norm,add_sub_add_left_eq_sub,←sub_smul,norm_smul,Real.norm_eq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_right (show ‖y-x‖ ≤ r by rw [←dist_eq_norm]; exact (mem_ball.mp hy).le) (abs_nonneg _)
  have P (t : ℝ) (ht : t ∈ Ico 0 b) :
      ∃ ε > 0, ∀ s ∈ Ico 0 b, |s-t| < ε →
        dist (g (F s)) (g (F t)) ≤ (L*r)*|s-t| ∧
        dist (f (F s)) (f (F t)) ≤ (C*r)*|s-t| := by
    obtain ⟨U,hU,hBound⟩ := hLocal (F t) (hMap ht)
    have hN : F ⁻¹' U ∈ 𝓝[Ico 0 b] t := hF t ht hU
    obtain ⟨ε,hε,hN'⟩ := Metric.mem_nhdsWithin_iff.mp hN
    refine ⟨ε,hε,fun s hs hh => ?_⟩
    have hsU : F s ∈ U := hN' ⟨by simpa only [mem_ball,Real.dist_eq] using hh,hs⟩
    obtain ⟨hG,hF⟩ := hBound (F s) (F t) ⟨hsU,hMap hs⟩ ⟨mem_of_mem_nhds hU,hMap ht⟩
    exact ⟨hG.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (slope s t hs ht) hL),
      hF.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (slope s t hs ht) hC)⟩
  exact ⟨fun t ht => by obtain ⟨ε,hε,h⟩ := P t ht; exact ⟨ε,hε,fun s hs hh => (h s hs hh).1⟩,
    fun t ht => by obtain ⟨ε,hε,h⟩ := P t ht; exact ⟨ε,hε,fun s hs hh => (h s hs hh).2⟩⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_local_projected_comparison_pays_both_disk_path_prices