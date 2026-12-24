import NULL_AREA_TEST_PRODUCT_R4
import Mathlib.Topology.Basic
import NULL_AREA_GRADIENT_READ

open Set Filter
open scoped Topology BigOperators
namespace EMClassification.AreaRecurrence

/-- Finite disjointness near distribution support turns the original
bounded product test into linear mass additivity on the same test space.
It is not necessary to replace the test functional by a measure. -/
theorem packed_tests_bound {X : Type*} [TopologicalSpace X]
    {T : Submodule ℝ (X → ℝ)} (μ : T →ₗ[ℝ] ℝ) (Z : Set X)
    (locality : ∀ {f g : T}, (∀ x ∈ Z, ∀ᶠ y in 𝓝 x, f.1 y = g.1 y) → μ f = μ g)
    (C : ℝ) (bound : ∀ f : T, (∀ x, f.1 x ∈ Icc (0:ℝ) 1) → μ f ≤ C)
    {n : ℕ} (tests : Fin n → T) (b : T)
    (hb : ∀ x, b.1 x = 1 - ∏ j, (1 - (tests j).1 x))
    (hrange : ∀ j x, (tests j).1 x ∈ Icc (0:ℝ) 1)
    (hsep : ∀ x ∈ Z, ∀ᶠ y in 𝓝 x, ∀ i j, i ≠ j → (tests i).1 y * (tests j).1 y = 0) :
    ∑ j, μ (tests j) ≤ C := by
  have hEq : μ b = μ (∑ j, tests j) := by
    apply locality
    intro x hx
    filter_upwards [hsep x hx] with y hy
    have h := recurrent_product_test_eq_sum Finset.univ (fun j : Fin n => (tests j).1 y)
      (fun i _ j _ hij => hy i j hij)
    simp only [hb,Submodule.coe_sum,Finset.sum_apply]
    exact h
  have hbound : μ b ≤ C := bound b fun x => hb x ▸
    recurrent_product_test_mem_Icc Finset.univ (fun j : Fin n => (tests j).1 x)
      (fun j _ => hrange j x)
  rwa [hEq,map_sum] at hbound

/-- The number of pairwise separated translates cannot be arbitrarily
large if one translate has positive value and all share that value. -/
theorem no_arbitrary_packing (C v : ℝ) (hv : 0 < v)
    (h : ∀ n : ℕ, (n : ℝ) * v ≤ C) : False := by
  obtain ⟨n,hn⟩ := exists_nat_gt (C/v)
  exact (not_lt_of_ge (h n)) ((div_lt_iff₀ hv).mp hn)

end EMClassification.AreaRecurrence

#print axioms EMClassification.AreaRecurrence.packed_tests_bound
#print axioms EMClassification.AreaRecurrence.no_arbitrary_packing
