import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_HOLDER_RANGE_LOADS_EXACT_R2

/-! Chartwise Hölder residuals control the entire physical
range, including the common bounded-continuous height. This
gives a bounded lift of compatible chartwise linear maps. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Metric ContinuousLinearMap
open scoped Topology BoundedContinuousFunction ContDiff BigOperators
noncomputable section
variable {B ι E : Type*} [TopologicalSpace B] [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def actualFillingNativeHolderRangeChartSlots
    (A : ActualFillingHolderAtlas B ι) (α : ℝ) (m : (B→ᵇℝ)→L[ℝ]ℝ) :
    ActualFillingNormalizedHolderRange A α m→L[ℝ]
        (∀ i,actualGraphHolderSubmodule (A.core i) α) :=
  (ContinuousLinearMap.snd ℝ _ _).comp
    (actualFillingTopologicalTestKernel (actualFillingHolderAtlasOrderZeroTest A α m)).subtypeL

set_option maxHeartbeats 1850000 in
theorem actualFilling_native_Holder_range_norm_eq_true_finite_chart_norm
    (A : ActualFillingHolderAtlas B ι) (α : ℝ) (m : (B→ᵇℝ)→L[ℝ]ℝ)
    (u : ActualFillingNormalizedHolderRange A α m) :
    ‖u‖=‖actualFillingNativeHolderRangeChartSlots A α m u‖ := by
  let t := actualFillingNativeHolderRangeChartSlots A α m u
  have tR : t=u.val.2 := rfl
  have U : ‖u.val.1‖≤‖t‖ := by
    apply (BoundedContinuousFunction.norm_le (norm_nonneg t)).2
    intro x
    obtain ⟨i,ix,iy⟩ := A.cover x
    let y : A.core i := ⟨A.chart i x,interior_subset iy⟩
    have Y := (actualFilling_holder_range_same_physical_reads A α m u).2 i y
    change u.val.1 ((A.chart i).symm (A.chart i x))=(u.val.2 i).val.1 y at Y
    rw [(A.chart i).left_inv ix] at Y
    rw [Y]
    refine ((u.val.2 i).val.1.norm_coe_le_norm y).trans ?_
    have n : ‖(u.val.2 i).val.1‖≤‖u.val.2 i‖ := le_max_left _ _
    refine n.trans ?_
    rw [←tR]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg t)).mp le_rfl i
  change max ‖u.val.1‖ ‖u.val.2‖=‖t‖
  rw [←tR,max_eq_right U]

theorem actualFilling_native_Holder_range_chart_slots_injective
    (A : ActualFillingHolderAtlas B ι) (α : ℝ) (m : (B→ᵇℝ)→L[ℝ]ℝ) :
    Injective (actualFillingNativeHolderRangeChartSlots A α m) := by
  intro u v E
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  rw [actualFilling_native_Holder_range_norm_eq_true_finite_chart_norm A α m,map_sub,E,sub_self,norm_zero]

set_option maxHeartbeats 1650000 in
theorem actualFilling_compatible_native_chart_linear_rows_lift_to_actual_meanZero_range
    (A : ActualFillingHolderAtlas B ι) (α : ℝ) (m : (B→ᵇℝ)→L[ℝ]ℝ)
    (P : E→L[ℝ](∀ i,actualGraphHolderSubmodule (A.core i) α))
    (H : ∀ x,∃ y : ActualFillingNormalizedHolderRange A α m,
      actualFillingNativeHolderRangeChartSlots A α m y=P x) :
    ∃ L : E→L[ℝ]ActualFillingNormalizedHolderRange A α m,
      (actualFillingNativeHolderRangeChartSlots A α m).comp L=P := by
  choose y Y using H
  let J := actualFillingNativeHolderRangeChartSlots A α m
  have I := actualFilling_native_Holder_range_chart_slots_injective A α m
  let Q : E→ₗ[ℝ]ActualFillingNormalizedHolderRange A α m :=
    { toFun := y
      map_add' := fun x z=>I (by
        change J (y (x+z))=J (y x+y z)
        have j (a : E) : J (y a)=P a := Y a
        calc
          _ = P (x+z) := j _
          _ = P x+P z := map_add P x z
          _ = J (y x)+J (y z) := congrArg₂ (·+·) (j x).symm (j z).symm
          _ = _ := (map_add J (y x) (y z)).symm)
      map_smul' := fun c x=>I (by
        change J (y (c • x))=J (c • y x)
        have j (a : E) : J (y a)=P a := Y a
        calc
          _ = P (c • x) := j _
          _ = c • P x := map_smul P c x
          _ = c • J (y x) := congrArg (c • ·) (j x).symm
          _ = _ := (map_smul J c (y x)).symm) }
  let L := Q.mkContinuous ‖P‖ (fun x=>by
    change ‖y x‖≤_
    rw [actualFilling_native_Holder_range_norm_eq_true_finite_chart_norm A α m,Y]
    exact P.le_opNorm x)
  exact ⟨L,ContinuousLinearMap.ext (fun x=>Y x)⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_Holder_range_norm_eq_true_finite_chart_norm
#print axioms EMClassification.Tod4.actualFilling_compatible_native_chart_linear_rows_lift_to_actual_meanZero_range
