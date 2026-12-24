import NULL_AREA_COUNTABLE_TRANSPORT

open Set Filter Function MeasureTheory
namespace EMClassification
noncomputable section

/-- The disjoint label-cell projected integrals cover the actual
graph after discarding only a measure-zero union of critical and
terminal images. This is the precise countable signed summation
used across distinct spherical charts. -/
theorem nullArea_graphLabel_countable_sum {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (A : Set X) (C : ℕ → Set X)
    (hC : ∀ n, MeasurableSet (C n)) (hd : Pairwise (Disjoint on C))
    (hCA : ∀ n, C n ⊆ A) (hNull : μ (A \ ⋃ n, C n) = 0)
    (w : X → ℝ) (hI : IntegrableOn w A μ) (s : ℕ → ℝ)
    (hRead : ∀ n, s n = ∫ x in C n, w x ∂μ) :
    HasSum s (∫ x in A, w x ∂μ) := by
  have hsub : (⋃ n, C n) ⊆ A := iUnion_subset hCA
  have hw := hasSum_integral_iUnion hC hd (hI.mono_set hsub)
  have hEq : (⋃ n, C n) =ᵐ[μ] A := by
    have hAE : ∀ᵐ x ∂μ, x ∉ A \ ⋃ n, C n := by
      rw [ae_iff,show {x | ¬ x ∉ A \ ⋃ n, C n} = A \ ⋃ n, C n by
        ext x; simp only [mem_ofPred_eq,not_not]]
      exact hNull
    filter_upwards [hAE] with x hx
    exact propext ⟨fun h => hsub h, fun ha => by_contra fun h => hx ⟨ha,h⟩⟩
  have he : (∫ x in ⋃ n, C n, w x ∂μ) = ∫ x in A, w x ∂μ :=
    setIntegral_congr_set hEq
  rw [he] at hw
  exact hw.congr_fun (fun n => hRead n)

end
end EMClassification
#print axioms EMClassification.nullArea_graphLabel_countable_sum
