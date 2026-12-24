import NULL_AREA_HORIZONTAL_NO_EXTRA

open Set Filter Function MeasureTheory
namespace EMClassification
noncomputable section

/-- Removing the horizontal artificial faces leaves the full
product integral unchanged wherever the weighted divergence and
the moving-height trace vanish off the selected slice interval. -/
theorem nullArea_horizontal_trim {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [SFinite μ] {a c : ℝ}
    (D : (Y × ℝ) × ℝ → ℝ)
    (hD : ∀ p, p.1.2 ∉ Ioc a c → D p = 0) :
    (∫ p : (Y × ℝ) × ℝ, D p ∂(μ.prod volume).prod volume) =
      ∫ p : (Y × ℝ) × ℝ, D p ∂(μ.prod (volume.restrict (Ioc a c))).prod volume := by
  let A : Set (Y × ℝ) := Set.univ ×ˢ Ioc a c
  let B : Set ((Y × ℝ) × ℝ) := A ×ˢ Set.univ
  have hA : μ.prod (volume.restrict (Ioc a c)) = (μ.prod volume).restrict A := by
    rw [← Measure.prod_restrict]
    exact congrArg (fun ν : Measure Y => ν.prod (volume.restrict (Ioc a c)))
      Measure.restrict_univ.symm
  have hB : ((μ.prod volume).restrict A).prod volume = ((μ.prod volume).prod volume).restrict B :=
    Measure.restrict_prod_eq_prod_univ A
  have hm : MeasurableSet B := (MeasurableSet.univ.prod measurableSet_Ioc).prod MeasurableSet.univ
  rw [hA,hB,← integral_indicator hm]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro p
  by_cases h : p.1.2 ∈ Ioc a c
  · exact (indicator_of_mem (show p ∈ B from ⟨⟨mem_univ _,h⟩,mem_univ _⟩) _).symm
  · rw [indicator_of_notMem (show p ∉ B from fun hh => h hh.1.2),hD p h]

end
end EMClassification
#print axioms EMClassification.nullArea_horizontal_trim
