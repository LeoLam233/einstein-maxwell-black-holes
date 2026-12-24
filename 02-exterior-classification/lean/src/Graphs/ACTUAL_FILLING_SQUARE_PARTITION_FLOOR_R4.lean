import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Group.Real

/-! A genuine square partition has a uniformly nonvanishing
coordinate on a finite cover. This is the physical
localization used to read the original weak derivative from
the weighted chart Hilbert completion. -/
namespace EMClassification.Tod4
open Set Filter Function Metric TopologicalSpace
open scoped Topology BigOperators
noncomputable section

theorem actualFilling_square_partition_uniform_nonzero
    {ι : Type*} [Fintype ι] {X : Type*} [TopologicalSpace X]
    (β : ι→X→ℝ) (C : ∀ i,Continuous (β i))
    (unit : ∀ x,∑ i : ι,(β i x)^2=1) :
    ∃ δ>0,∀ x,∃ i,∀ᶠ y in 𝓝 x,δ≤|β i y| := by
  let n : ℝ := Fintype.card ι
  have n₀ : 0≤n := by dsimp only [n]; positivity
  let d := 1/(n+1)
  have D : 0<n+1 := by positivity
  have d₀ : 0<d := div_pos zero_lt_one D
  refine ⟨d/2,half_pos d₀,?_⟩
  intro x
  have nch : n*d^2<1 := by
    have h : n<(n+1)^2 := by nlinarith only [sq_nonneg n,n₀]
    dsimp only [d]
    rw [div_pow,one_pow,←mul_div_assoc,mul_one]
    exact (div_lt_one (sq_pos_of_pos D)).mpr h
  have E : ∃ i,d≤|β i x| := by
    by_contra! bad
    have H : (∑ i : ι,(β i x)^2)≤n*d^2 := by
      calc
        _ ≤ ∑ i : ι,d^2 := Finset.sum_le_sum (fun i _=>by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (β i x)) (bad i).le 2)
        _ = _ := by simp [n,nsmul_eq_mul]
    rw [unit] at H
    exact (not_lt_of_ge H) nch
  obtain ⟨i,I⟩ := E
  refine ⟨i,?_⟩
  have F : d / 2 < |β i x| := (half_lt_self d₀).trans_le I
  by_cases s : 0≤β i x
  · rw [abs_of_nonneg s] at F
    filter_upwards [(C i).continuousAt.eventually (Ioi_mem_nhds F)] with y hy
    exact (show d/2≤β i y from hy.le).trans (le_abs_self _)
  · rw [abs_of_neg (lt_of_not_ge s)] at F
    have N : β i x< -(d/2) := by linarith only [F]
    filter_upwards [(C i).continuousAt.eventually (Iio_mem_nhds N)] with y hy
    have Z : d/2≤ -(β i y) := by have z : β i y< -(d/2) := hy; linarith only [z]
    exact Z.trans (neg_le_abs _)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_square_partition_uniform_nonzero
