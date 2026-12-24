import Mathlib.Data.Finset.Card
import Mathlib.Topology.Sequences

open Filter
namespace EMClassification

/-- A sequence of causal-station words of uniformly bounded length has
one exact word on a strictly increasing subsequence. The encoding uses
optional entries, so words of different lengths are never identified. -/
theorem actualArrival_fixedWord_of_length_le
    {I : Type*} [Finite I] (B : ℕ) (w : ℕ → List I)
    (h : ∀ n, (w n).length ≤ B) :
    ∃ (v : List I) (f : ℕ → ℕ), StrictMono f ∧ ∀ n, w (f n) = v := by
  let code (l : List I) (i : Fin B) := l[i.val]?
  have he : ∃ᶠ n in atTop, ∃ c : Fin B → Option I, code (w n) = c :=
    Frequently.of_forall fun n => ⟨code (w n),rfl⟩
  obtain ⟨c,hc⟩ := Filter.frequently_exists.mp he
  obtain ⟨f,hf,hword⟩ := extraction_forall_of_frequently (fun _ : ℕ => hc)
  refine ⟨w (f 0),f,hf,fun n => ?_⟩
  apply List.ext_getElem?
  intro j
  by_cases hj : j < B
  · exact congrFun ((hword n).trans (hword 0).symm) ⟨j,hj⟩
  · rw [List.getElem?_eq_none ((h (f n)).trans (Nat.le_of_not_gt hj)),
      List.getElem?_eq_none ((h (f 0)).trans (Nat.le_of_not_gt hj))]

/-- Compression to words with distinct stations provides the original
uniform bound, hence a fixed exact station word on a subsequence. -/
theorem actualArrival_fixedWord_of_nodup
    {I : Type*} [Finite I] (w : ℕ → List I) (h : ∀ n, (w n).Nodup) :
    ∃ (v : List I) (f : ℕ → ℕ), StrictMono f ∧
      v.Nodup ∧ ∀ n, w (f n) = v := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  obtain ⟨v,f,hf,he⟩ := actualArrival_fixedWord_of_length_le (Fintype.card I) w
    (fun n => by
      rw [← List.toFinset_card_of_nodup (h n)]
      exact Finset.card_le_card (Finset.subset_univ _))
  exact ⟨v,f,hf,he 0 ▸ h (f 0),he⟩

end EMClassification

#print axioms EMClassification.actualArrival_fixedWord_of_length_le
#print axioms EMClassification.actualArrival_fixedWord_of_nodup
