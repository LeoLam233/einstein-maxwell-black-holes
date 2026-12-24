import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_HOLDER_RANGE_NORM_GLUING_R4

/-! Evaluate the genuine normalized Hölder residual by its
global physical bounded-continuous slot, before choosing an
interior chart. The scalar ray derivative therefore does not
run an elaboration-heavy dependent finite-chart projection. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace ContinuousLinearMap
open scoped Topology BoundedContinuousFunction
noncomputable section
variable {B ι : Type*} [TopologicalSpace B] [Fintype ι]

def actualFillingNativeRangePhysicalEval
    (A : ActualFillingHolderAtlas B ι) (α : ℝ) (m : (B→ᵇℝ)→L[ℝ]ℝ) (x : B) :
    ActualFillingNormalizedHolderRange A α m→L[ℝ]ℝ :=
  ((BoundedContinuousFunction.evalCLM (𝕜:=ℝ) x).comp (ContinuousLinearMap.fst ℝ _ _)).comp
    (actualFillingTopologicalTestKernel (actualFillingHolderAtlasOrderZeroTest A α m)).subtypeL

omit [Fintype ι] in
theorem actualFillingNativeRangePhysicalEval_reads_same
    (A : ActualFillingHolderAtlas B ι) (α : ℝ) (m : (B→ᵇℝ)→L[ℝ]ℝ) (x : B)
    (u : ActualFillingNormalizedHolderRange A α m) :
    actualFillingNativeRangePhysicalEval A α m x u=u.val.1 x := rfl

section ScalarRay
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def actualFillingVerticalHeightTrial (s : ℝ) (u v : X) (t : ℝ) : ℝ×X :=
  (s,u+t • v)

theorem actualFillingVerticalHeightTrial_hasDeriv (s : ℝ) (u v : X) :
    HasDerivAt (actualFillingVerticalHeightTrial s u v) (0,v) 0 := by
  have H : HasDerivAt (fun t : ℝ=>u+t • v) v 0 := by
    simpa only [one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add u
  exact (hasDerivAt_const (0:ℝ) s).prodMk H

theorem actualFillingVerticalHeightTrial_limit (s : ℝ) (u v : X) :
    Tendsto (actualFillingVerticalHeightTrial s u v) (𝓝 0) (𝓝 (s,u)) := by
  have C := (actualFillingVerticalHeightTrial_hasDeriv s u v).continuousAt
  have R : actualFillingVerticalHeightTrial s u v 0=(s,u) := by simp [actualFillingVerticalHeightTrial]
  exact R ▸ C.tendsto

theorem actualFilling_native_scalar_partial_reads_same_actual_vertical_variation
    (F : ℝ×X→Y) (L : ℝ×X→L[ℝ]Y) (J : Y→L[ℝ]ℝ)
    (s : ℝ) (u v : X) (H : HasStrictFDerivAt F L (s,u))
    (f : ℝ→ℝ) (c : ℝ) (D : HasDerivAt f c 0)
    (R : (fun t=>J (F (actualFillingVerticalHeightTrial s u v t)))=ᶠ[𝓝 (0:ℝ)] f) :
    J (L (0,v))=c := by
  have A : HasFDerivAt (fun p=>J (F p)) (J.comp L) (s,u) :=
    J.hasFDerivAt.comp (s,u) H.hasFDerivAt
  have e : actualFillingVerticalHeightTrial s u v 0=(s,u) := by simp [actualFillingVerticalHeightTrial]
  have A' : HasFDerivAt (fun p=>J (F p)) (J.comp L) (actualFillingVerticalHeightTrial s u v 0) :=
    e.symm ▸ A
  have C := A'.comp_hasDerivAt (0:ℝ) (actualFillingVerticalHeightTrial_hasDeriv s u v)
  exact C.unique (D.congr_of_eventuallyEq R)

end ScalarRay
end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFillingNativeRangePhysicalEval_reads_same
#print axioms EMClassification.Tod4.actualFillingVerticalHeightTrial_limit
#print axioms EMClassification.Tod4.actualFilling_native_scalar_partial_reads_same_actual_vertical_variation
