import Mathlib.MeasureTheory.Integral.Bochner.Set

open Set Filter Function MeasureTheory
namespace EMClassification
noncomputable section

/-- Two domain descriptions agreeing on the compact tested support
give identical signed volume integrals, even if they differ off the
original chart. -/
theorem nullArea_setIntegral_support_congr {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {A B C : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (w : X → ℝ) (hW : support w ⊆ C)
    (hAB : ∀ x ∈ C, x ∈ A ↔ x ∈ B) :
    (∫ x in A, w x ∂μ) = ∫ x in B, w x ∂μ := by
  classical
  rw [← integral_indicator hA,← integral_indicator hB]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  by_cases hx : x ∈ C
  · have h := hAB x hx
    by_cases hA' : x ∈ A
    · rw [indicator_of_mem hA',indicator_of_mem (h.mp hA')]
    · rw [indicator_of_notMem hA',indicator_of_notMem (fun hB' => hA' (h.mpr hB'))]
  · have h0 : w x = 0 := by
      by_contra hn
      exact hx (hW hn)
    rw [Set.indicator_apply,Set.indicator_apply,h0]
    simp

end
end EMClassification
#print axioms EMClassification.nullArea_setIntegral_support_congr
