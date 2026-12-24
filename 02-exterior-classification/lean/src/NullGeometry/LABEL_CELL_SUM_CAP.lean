import NULL_AREA_COUNTABLE_TRANSPORT

open Set Filter Function MeasureTheory
namespace EMClassification
noncomputable section

/-- Sum genuinely disjoint sphere-label caps. The upper bound is
the original finite induced area, not the sum of overlapping
stereographic chart areas. -/
theorem nullArea_labelCell_tsum_cap {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsFiniteMeasure ν] (C : ℕ → Set Y)
    (hC : ∀ n, MeasurableSet (C n)) (hd : Pairwise (Disjoint on C))
    (hUnion : (⋃ n, C n) = univ) (v : ℕ → ℝ)
    (hv : Summable v) (h : ∀ n, v n ∈ Icc (0:ℝ) ((ν (C n)).toReal)) :
    (∑' n, v n) ∈ Icc (0:ℝ) ((ν univ).toReal) := by
  have hh := hasSum_integral_iUnion hC hd
    (show IntegrableOn (fun _ : Y => (1:ℝ)) (⋃ n, C n) ν from (integrable_const _).integrableOn)
  rw [hUnion] at hh
  have hS : HasSum (fun n => (ν (C n)).toReal) ((ν univ).toReal) := by
    have he (A : Set Y) : (∫ _ in A, (1:ℝ) ∂ν) = (ν A).toReal := by
      rw [integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply_univ,mul_one]
    simp_rw [he] at hh
    exact hh
  refine ⟨tsum_nonneg (fun n => (h n).1),?_⟩
  rw [← hS.tsum_eq]
  exact hv.tsum_le_tsum (fun n => (h n).2) hS.summable

end
end EMClassification
#print axioms EMClassification.nullArea_labelCell_tsum_cap
