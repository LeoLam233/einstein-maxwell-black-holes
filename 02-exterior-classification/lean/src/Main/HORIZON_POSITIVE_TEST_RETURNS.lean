import HORIZON_DISJOINT_TRANSLATED_BUMPS_R3
import NULL_AREA_FINITE_PACKING_R5

open Set Filter Function
open scoped Topology BigOperators
namespace EMClassification
noncomputable section

/-- The finite-mass recurrence implication in the form used by the
original distribution: positivity of one localized test, invariance,
and local support produce arbitrarily late returns. -/
theorem horizon_positive_test_returns {X : Type*} [TopologicalSpace X]
    {T : Submodule ℝ (X → ℝ)} (μ : T →ₗ[ℝ] ℝ) {Z U : Set X}
    (locality : ∀ {f g : T}, (∀ x ∈ Z, ∀ᶠ y in 𝓝 x, f.1 y = g.1 y) → μ f = μ g)
    (C : ℝ) (bound : ∀ f : T, (∀ x, f.1 x ∈ Icc (0:ℝ) 1) → μ f ≤ C)
    (G : X → X) (hG : Continuous G) (hZ : MapsTo G Z Z)
    (tr : T → ℕ → T) (htr : ∀ f n x, (tr f n).1 x = f.1 ((G^[n]) x))
    (hinv : ∀ f n, μ (tr f n) = μ f)
    (mkProduct : ∀ {n : ℕ} (tests : Fin n → T), ∃ b : T,
      ∀ x, b.1 x = 1 - ∏ j, (1 - (tests j).1 x))
    (f : T) (hU : tsupport f.1 ⊆ U) (hf : 0 < μ f)
    (hrange : ∀ x, f.1 x ∈ Icc (0:ℝ) 1) (N : ℕ) :
    ∃ n > N, ∃ z ∈ U ∩ Z, (G^[n]) z ∈ U := by
  by_contra! hno
  let q := N+1
  have hq : N < q := Nat.lt_succ_self N
  apply AreaRecurrence.no_arbitrary_packing C (μ f) hf
  intro n
  let fs : Fin n → T := fun j => tr f (j.val*q)
  obtain ⟨b,hb⟩ := mkProduct fs
  have hsep (x : X) (hx : x ∈ Z) :
      ∀ᶠ y in 𝓝 x, ∀ i j, i ≠ j → (fs i).1 y * (fs j).1 y = 0 := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    by_cases h : i = j
    · exact Eventually.of_forall (fun _ hn => (hn h).elim)
    · have h' : i.val ≠ j.val := fun e => h (Fin.ext e)
      filter_upwards [horizon_iterate_bumps_disjoint_near G hG hZ f.1 hU hq hno hx h'] with y hy _
      simpa only [fs,htr] using hy
  have h := AreaRecurrence.packed_tests_bound μ Z locality C bound fs b hb
    (fun j x => by simpa only [fs,htr] using hrange ((G^[j.val*q]) x)) hsep
  simpa only [fs,hinv,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using h

end
end EMClassification
#print axioms EMClassification.horizon_positive_test_returns
