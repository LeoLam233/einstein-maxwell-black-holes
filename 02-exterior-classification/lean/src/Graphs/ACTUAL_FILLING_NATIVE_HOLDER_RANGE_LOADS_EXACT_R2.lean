import TOD4_GRAPH_ACTUAL_FILLING_HOLDER_TRUE_NORMED_R2
import TOD4_GRAPH_ACTUAL_HOLDER_BANACH_BILINEAR_PRODUCT_R5
import TOD4_SCHAUDER_ACTUAL_HOLDER_SCALAR_ARITHMETIC_R2

/-! The actual range of the compact graph residual is exactly
one physical mean-zero C^α scalar. Chart slots carry the
norm, but they do not make another independent load. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Metric ContinuousLinearMap
open scoped Topology BoundedContinuousFunction ContDiff BigOperators
noncomputable section
variable {B ι : Type*} [TopologicalSpace B] [Fintype ι]

omit [Fintype ι] in
theorem actualFilling_same_Holder_range_function_injective
    (A : ActualFillingHolderAtlas B ι) (α : ℝ) (m : (B→ᵇℝ)→L[ℝ]ℝ)
    (f g : ActualFillingNormalizedHolderRange A α m) (E : ∀ x,f.val.1 x=g.val.1 x) :
    f=g := by
  apply Subtype.ext
  refine Prod.ext (BoundedContinuousFunction.ext E) (funext ?_)
  intro i
  apply actualGraphHolderPair_ext_value α
  intro y
  have F := (actualFilling_holder_range_same_physical_reads A α m f).2 i y
  have G := (actualFilling_holder_range_same_physical_reads A α m g).2 i y
  exact F.symm.trans ((E ((A.chart i).symm y.val)).trans G)

set_option maxHeartbeats 1500000 in
theorem actualFilling_same_Holder_range_sup_and_chart_bounds_from_native_slots
    (A : ActualFillingHolderAtlas B ι) (α : ℝ) (m : (B→ᵇℝ)→L[ℝ]ℝ)
    (u : ActualFillingNormalizedHolderRange A α m) :
    ∃ L>0,∀ i,ActualGraphLocalScalarHolderBound (A.core i) α L (u.val.1∘(A.chart i).symm) := by
  let C := ∑ i : ι,‖u.val.2 i‖
  have C₀ : 0≤C := Finset.sum_nonneg (fun i _=>norm_nonneg (u.val.2 i))
  let L := 1+C
  have B (i : ι) : ‖u.val.2 i‖≤L := by
    have r : ‖u.val.2 i‖≤C := Finset.single_le_sum (fun j _=>norm_nonneg (u.val.2 j)) (Finset.mem_univ i)
    dsimp only [L]
    linarith only [r]
  refine ⟨L,by dsimp only [L];positivity,?_⟩
  intro i
  have Z := (actualFilling_holder_range_same_physical_reads A α m u).2 i
  refine ⟨fun y Y=>?_,fun y Y z T=>?_⟩
  · change |u.val.1 ((A.chart i).symm y)|≤L
    rw [Z ⟨y,Y⟩,←Real.norm_eq_abs]
    exact (((u.val.2 i).val.1.norm_coe_le_norm ⟨y,Y⟩).trans (le_max_left _ _)).trans (B i)
  · change |u.val.1 ((A.chart i).symm y)-u.val.1 ((A.chart i).symm z)|≤L*‖y-z‖^α
    rw [Z ⟨y,Y⟩,Z ⟨z,T⟩]
    have h := actualGraphHolder_carries_same_holder_seminorm (A.core i) α (u.val.2 i) ⟨y,Y⟩ ⟨z,T⟩
    change |(u.val.2 i).val.1 ⟨y,Y⟩-(u.val.2 i).val.1 ⟨z,T⟩|≤‖u.val.2 i‖*(dist y z)^α at h
    rw [dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_right (B i) (Real.rpow_nonneg (norm_nonneg _) _))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_same_Holder_range_function_injective
#print axioms EMClassification.Tod4.actualFilling_same_Holder_range_sup_and_chart_bounds_from_native_slots
