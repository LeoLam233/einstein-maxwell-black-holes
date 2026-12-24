import NULL_AREA_DISJOINT_BOREL_R3
import Mathlib.MeasureTheory.Measure.Sum

open Set Filter Function MeasureTheory
namespace EMClassification
noncomputable section

variable {X : Type*} [MeasurableSpace X]

/-- A countable written-coordinate density family glues independently
of the disjoint Borel refinement once its true measures agree on the
overlap. Used both for the original Lorentzian volume and for the
positive induced measure of the compact original sphere. -/
theorem nullArea_measure_glue (U P : ℕ → Set X) (m : ℕ → Measure X)
    (hU : ∀ n, MeasurableSet (U n)) (hP : ∀ n, MeasurableSet (P n))
    (hsub : ∀ n, P n ⊆ U n) (hdisj : Pairwise (Disjoint on P))
    (hcover : (⋃ n, P n) = univ)
    (hcompat : ∀ i j, (m i).restrict (U i ∩ U j) = (m j).restrict (U i ∩ U j)) :
    ∃ μ : Measure X, ∀ n, μ.restrict (U n) = (m n).restrict (U n) := by
  let μ : Measure X := Measure.sum (fun n => (m n).restrict (P n))
  refine ⟨μ,fun n => ?_⟩
  ext A hA
  rw [Measure.restrict_apply hA]
  rw [show μ (A ∩ U n) = ∑' i, (m i).restrict (P i) (A ∩ U n) from
    Measure.sum_apply _ (hA.inter (hU n))]
  rw [Measure.restrict_apply hA]
  have he (i : ℕ) : (m i).restrict (P i) (A ∩ U n) = m n ((A ∩ U n) ∩ P i) := by
    rw [Measure.restrict_apply (hA.inter (hU n))]
    have hs : (A ∩ U n) ∩ P i ⊆ U i ∩ U n := fun _ hx => ⟨hsub i hx.2,hx.1.2⟩
    have hS := (hA.inter (hU n)).inter (hP i)
    have hme := congrArg (fun μ : Measure X => μ ((A ∩ U n) ∩ P i)) (hcompat i n)
    rwa [Measure.restrict_apply hS,Measure.restrict_apply hS,inter_eq_self_of_subset_left hs] at hme
  simp_rw [he]
  rw [← measure_iUnion (fun i j hij => (hdisj hij).mono inter_subset_right inter_subset_right)
    (fun i => (hA.inter (hU n)).inter (hP i))]
  rw [← inter_iUnion,hcover,inter_univ]

end
end EMClassification
#print axioms EMClassification.nullArea_measure_glue
