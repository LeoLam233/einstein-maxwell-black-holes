import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_HOLDER_RANGE_LOADS_EXACT_R2
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_C1_CURRENT_FIXED_MEAN_R7
import TOD4_GRAPH_ACTUAL_HOLDER_BANACH_BUNDLE_R5

/-! The actual registered physical residual is packaged in
the large Hölder target only after reading its same finite
chart fields and its genuine volume integral. No additional
projection changes the residual or the mean. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Metric ContinuousLinearMap
open EMClassification.Tod3.SpinClifford
open scoped Topology BoundedContinuousFunction ContDiff BigOperators ENNReal
noncomputable section
variable {B ι : Type*} [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B] [Fintype ι]

set_option maxHeartbeats 1750000 in
theorem actualFilling_native_range_from_same_compatible_Holder_chart_residual
    (A : ActualFillingHolderAtlas B ι) (α : ℝ)
    (μ : Measure B) [IsFiniteMeasure μ]
    (r : B→ℝ) (r0 : (∫ x,r x ∂μ)=0)
    (V : ∀ i,actualGraphHolderSubmodule (A.core i) α)
    (R : ∀ i (y : A.core i),(V i).val.1 y=r ((A.chart i).symm y.val)) :
    ∃ F : ActualFillingNormalizedHolderRange A α (actualFillingHolderSamePhysicalMean μ),
      (F.val.1:B→ℝ)=r ∧ F.val.2=V := by
  let Z := ∑ i : ι,‖(V i).val.1‖
  have rb (x : B) : ‖r x‖≤Z := by
    obtain ⟨i,ix,iy⟩ := A.cover x
    let y : A.core i := ⟨A.chart i x,interior_subset iy⟩
    have rd := R i y
    change (V i).val.1 y=r ((A.chart i).symm (A.chart i x)) at rd
    rw [(A.chart i).left_inv ix] at rd
    rw [←rd]
    exact ((V i).val.1.norm_coe_le_norm y).trans
      (Finset.single_le_sum (fun j _=>norm_nonneg ((V j).val.1)) (Finset.mem_univ i))
  have C : Continuous r := by
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨i,ix,iy⟩ := A.cover x
    let e := A.chart i
    let U := e.source∩e ⁻¹' interior (A.core i)
    have uO : IsOpen U := e.continuousOn.isOpen_inter_preimage e.open_source isOpen_interior
    have xU : x∈U := ⟨ix,iy⟩
    let a : U→A.core i := fun y=>⟨e y.val,interior_subset y.property.2⟩
    have E : U.domRestrict r=(V i).val.1∘a := by
      funext y
      have rd := R i (a y)
      change r y.val=(V i).val.1 (a y)
      change (V i).val.1 (a y)=r (e.symm (e y.val)) at rd
      rwa [e.left_inv y.property.1,eq_comm] at rd
    have aC : Continuous a := by
      apply Continuous.subtype_mk
      exact continuousOn_iff_continuous_domRestrict.mp (e.continuousOn.mono inter_subset_left)
    have rC : ContinuousOn r U := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      rw [E]
      exact (V i).val.1.continuous.comp aC
    exact rC.continuousAt (uO.mem_nhds xU)
  let Q : B→ᵇℝ := BoundedContinuousFunction.mkOfBound ⟨r,C⟩ (2*Z) (fun x y=>by
    change dist (r x) (r y)≤2*Z
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans ((add_le_add (rb x) (rb y)).trans_eq (by ring)))
  have Q₀ : actualFillingHolderSamePhysicalMean μ Q=0 := by
    change actualGraph_bounded_test_pair_CLM μ (fun _=>1) (integrable_const 1) Q=0
    rw [actualGraph_bounded_test_pair_CLM_eval]
    simp only [one_mul]
    change (∫ x,r x ∂μ)=0
    exact r0
  let F : ActualFillingNormalizedHolderRange A α (actualFillingHolderSamePhysicalMean μ) := ⟨(Q,V),by
    intro h
    rcases h with i|_
    · obtain ⟨i,y⟩ := i
      change r ((A.chart i).symm y.val)-(V i).val.1 y=0
      exact sub_eq_zero.mpr (R i y).symm
    · exact Q₀⟩
  exact ⟨F,rfl,rfl⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_range_from_same_compatible_Holder_chart_residual
