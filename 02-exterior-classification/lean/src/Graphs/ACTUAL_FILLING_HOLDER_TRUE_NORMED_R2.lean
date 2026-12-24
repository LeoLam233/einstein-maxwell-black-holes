import TOD4_GRAPH_ACTUAL_FILLING_HOLDER_TRUE_BANACH_R2
import Mathlib.Analysis.Normed.Group.Submodule
import Mathlib.Analysis.Normed.Module.Basic

/-! Fix the actual norms of the Holder carriers, not merely
their topological completeness. Explicitly choose the standard
submodule and finite product norms at the named endpoints. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace ContinuousLinearMap
open scoped Topology BoundedContinuousFunction
noncomputable section
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1800000

instance actualFillingHolderScalar_normGroup (S : Set SpaceModel) (α : ℝ) :
    NormedAddCommGroup (↥(actualGraphHolderSubmodule S α)) :=
  (actualGraphHolderSubmodule S α).normedAddCommGroup

instance actualFillingHolderScalar_normSpace (S : Set SpaceModel) (α : ℝ) :
    NormedSpace ℝ (↥(actualGraphHolderSubmodule S α)) :=
  Submodule.normedSpace (actualGraphHolderSubmodule S α)

instance actualFillingHolderOrderTwoLocal_normGroup (S : Set SpaceModel) (α : ℝ) :
    NormedAddCommGroup (ActualFillingClosedHolderJet S α) :=
  (actualFillingTopologicalTestKernel (actualFillingLocalHolderOrderTests (S:=S) α)).normedAddCommGroup

instance actualFillingHolderOrderTwoLocal_normSpace (S : Set SpaceModel) (α : ℝ) :
    NormedSpace ℝ (ActualFillingClosedHolderJet S α) :=
  Submodule.normedSpace (actualFillingTopologicalTestKernel (actualFillingLocalHolderOrderTests (S:=S) α))

variable {B ι : Type*} [TopologicalSpace B] [Fintype ι]

instance actualFillingHolderSource_normGroup (A : ActualFillingHolderAtlas B ι) (α : ℝ) (x : B) :
    NormedAddCommGroup (ActualFillingNormalizedHolderDomain A α x) := by
  letI : NormedAddCommGroup (∀ i,ActualFillingClosedHolderJet (A.core i) α) := Pi.normedAddCommGroup
  exact (actualFillingTopologicalTestKernel (actualFillingHolderAtlasOrderTwoTest A α x)).normedAddCommGroup

instance actualFillingHolderTarget_normGroup (A : ActualFillingHolderAtlas B ι) (α : ℝ)
    (mean : (B→ᵇℝ)→L[ℝ]ℝ) :
    NormedAddCommGroup (ActualFillingNormalizedHolderRange A α mean) := by
  letI : NormedAddCommGroup (∀ i,↥(actualGraphHolderSubmodule (A.core i) α)) := Pi.normedAddCommGroup
  exact (actualFillingTopologicalTestKernel (actualFillingHolderAtlasOrderZeroTest A α mean)).normedAddCommGroup

instance actualFillingHolderSource_normSpace (A : ActualFillingHolderAtlas B ι) (α : ℝ) (x : B) :
    NormedSpace ℝ (ActualFillingNormalizedHolderDomain A α x) := by
  letI : NormedAddCommGroup (∀ i,ActualFillingClosedHolderJet (A.core i) α) := Pi.normedAddCommGroup
  letI : NormedSpace ℝ (∀ i,ActualFillingClosedHolderJet (A.core i) α) := Pi.normedSpace
  exact Submodule.normedSpace (actualFillingTopologicalTestKernel (actualFillingHolderAtlasOrderTwoTest A α x))

instance actualFillingHolderTarget_normSpace (A : ActualFillingHolderAtlas B ι) (α : ℝ)
    (mean : (B→ᵇℝ)→L[ℝ]ℝ) :
    NormedSpace ℝ (ActualFillingNormalizedHolderRange A α mean) := by
  letI : NormedAddCommGroup (∀ i,↥(actualGraphHolderSubmodule (A.core i) α)) := Pi.normedAddCommGroup
  letI : NormedSpace ℝ (∀ i,↥(actualGraphHolderSubmodule (A.core i) α)) := Pi.normedSpace
  exact Submodule.normedSpace (actualFillingTopologicalTestKernel (actualFillingHolderAtlasOrderZeroTest A α mean))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFillingHolderSource_normSpace
#print axioms EMClassification.Tod4.actualFillingHolderTarget_normSpace