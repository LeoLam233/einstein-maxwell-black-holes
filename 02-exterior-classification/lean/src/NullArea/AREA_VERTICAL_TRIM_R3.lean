import NULL_AREA_VERTICAL_GLOBAL_R2

open Set Filter Function MeasureTheory
open scoped Topology
namespace EMClassification
noncomputable section

/-- After extending a chart vector by zero, removing the lower
artificial integration face does not change the integral. -/
theorem nullArea_vertical_trim {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [SFinite μ] {l : ℝ} (b : Y → ℝ)
    (D : Y × ℝ → ℝ) (hD : ∀ p, p.2 ≤ l → D p = 0) :
    (∫ p : Y × ℝ, (Iio (b p.1)).indicator (fun t => D (p.1,t)) p.2 ∂μ.prod volume) =
      ∫ p : Y × ℝ, (Ioo l (b p.1)).indicator (fun t => D (p.1,t)) p.2 ∂μ.prod volume := by
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro p
  change (Iio (b p.1)).indicator (fun t => D (p.1,t)) p.2 =
    (Ioo l (b p.1)).indicator (fun t => D (p.1,t)) p.2
  have he (t : ℝ) : t ∈ Ioo l (b p.1) ↔ l < t ∧ t < b p.1 := Iff.rfl
  by_cases hl : l < p.2
  · by_cases hb : p.2 < b p.1
    · rw [Set.indicator_of_mem (show p.2 ∈ Iio (b p.1) from hb),
        Set.indicator_of_mem ((he p.2).mpr ⟨hl,hb⟩)]
    · rw [Set.indicator_of_notMem (show p.2 ∉ Iio (b p.1) from hb),
        Set.indicator_of_notMem (fun h => hb ((he p.2).mp h).2)]
  · have hz := hD p (le_of_not_gt hl)
    rw [Set.indicator_of_notMem (fun h => hl ((he p.2).mp h).1)]
    by_cases hb : p.2 < b p.1
    · rw [Set.indicator_of_mem (show p.2 ∈ Iio (b p.1) from hb)]
      exact hz
    · rw [Set.indicator_of_notMem (show p.2 ∉ Iio (b p.1) from hb)]

end
end EMClassification
#print axioms EMClassification.nullArea_vertical_trim
