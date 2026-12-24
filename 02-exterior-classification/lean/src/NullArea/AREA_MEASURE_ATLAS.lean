import NULL_AREA_MEASURE_GLUE_R2
import Mathlib.Topology.Compactness.Lindelof

open Set Filter Function MeasureTheory
namespace EMClassification
noncomputable section

variable {X : Type*} [MeasurableSpace X]

/-- Combine a countable subcover with every member of a compatible
possibly uncountable original atlas. The measure reads correctly in
all original charts, including those not in the chosen subcover. -/
theorem nullArea_measure_glue_atlas {ι : Type*} (U : ι → Set X) (m : ι → Measure X)
    (hU : ∀ i, MeasurableSet (U i)) (cover : ℕ → ι)
    (hcover : univ ⊆ ⋃ n, U (cover n))
    (hcompat : ∀ i j, (m i).restrict (U i ∩ U j) = (m j).restrict (U i ∩ U j)) :
    ∃ μ : Measure X, ∀ i, μ.restrict (U i) = (m i).restrict (U i) := by
  obtain ⟨P,hP,hPsub,hPdisj,hPcover⟩ :=
    rayFlux_disjoint_borel_pieces univ (U ∘ cover)
      MeasurableSet.univ (fun n => hU (cover n)) hcover
  let μ : Measure X := Measure.sum (fun n => (m (cover n)).restrict (P n))
  refine ⟨μ,fun j => ?_⟩
  ext A hA
  rw [Measure.restrict_apply hA,Measure.restrict_apply hA,
    show μ (A ∩ U j) = ∑' n, (m (cover n)).restrict (P n) (A ∩ U j) from
      Measure.sum_apply _ (hA.inter (hU j))]
  have he (i : ℕ) : (m (cover i)).restrict (P i) (A ∩ U j) = m j ((A ∩ U j) ∩ P i) := by
    rw [Measure.restrict_apply (hA.inter (hU j))]
    have hs : (A ∩ U j) ∩ P i ⊆ U (cover i) ∩ U j := fun _ hx => ⟨hPsub i hx.2,hx.1.2⟩
    have hS := (hA.inter (hU j)).inter (hP i)
    have hme := congrArg (fun μ : Measure X => μ ((A ∩ U j) ∩ P i)) (hcompat (cover i) j)
    rwa [Measure.restrict_apply hS,Measure.restrict_apply hS,inter_eq_self_of_subset_left hs] at hme
  simp_rw [he]
  rw [← measure_iUnion (fun i j hij => (hPdisj hij).mono inter_subset_right inter_subset_right)
    (fun i => (hA.inter (hU j)).inter (hP i)),← inter_iUnion,hPcover,inter_univ]

end
end EMClassification
#print axioms EMClassification.nullArea_measure_glue_atlas
