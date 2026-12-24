import NULL_AREA_DIVERGENCE_FINITE_PARTITION_R2

open Set Filter Function
open scoped Topology ContDiff BigOperators
namespace EMClassification
noncomputable section

/-- Applying the partition to the *field*, not to the scalar test:
derivatives of partition factors sum to zero through the identity
of the actual vector fields. -/
theorem nullArea_chartDivergence_partition {ι : Type*} (G : Cov2) (s : Finset ι)
    (w : ι → SpaceTimeModel → ℝ) (V : SpaceTimeModel → SpaceTimeModel)
    (hs : ∀ x ∈ support V, ∑ i ∈ s, w i x = 1)
    {x : SpaceTimeModel} (hV : DifferentiableAt ℝ V x)
    (hw : ∀ i ∈ s, DifferentiableAt ℝ (w i) x) :
    chartVectorDivergence G V x =
      ∑ i ∈ s, chartVectorDivergence G (fun y => w i y • V y) x := by
  have he : (fun y => ∑ i ∈ s, w i y • V y) = V := by
    funext y
    rw [← Finset.sum_smul]
    by_cases hy : y ∈ support V
    · rw [hs y hy,one_smul]
    · rw [notMem_support.mp hy,smul_zero]
  have h := nullArea_chartDivergence_finset G s (fun i y => w i y • V y)
    (x:=x) (fun i hi => (hw i hi).smul hV)
  rw [he] at h
  exact h

end
end EMClassification
#print axioms EMClassification.nullArea_chartDivergence_partition
