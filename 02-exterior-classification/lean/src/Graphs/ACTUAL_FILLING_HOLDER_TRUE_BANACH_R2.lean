import TOD4_GRAPH_ACTUAL_FILLING_HOLDER_GLOBAL_NATIVE_SPACE_R5

/-! Both large Hölder normed carriers are complete. Their actual
closed conditions are the ordinary axis FTC on each chart,
agreement with one physical scalar, and the prescribed
normalization, rather than smooth approximation in C^α. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace ContinuousLinearMap
open scoped Topology BoundedContinuousFunction
noncomputable section

instance actualFilling_closed_local_holder_complete (S : Set SpaceModel) (α : ℝ) :
    CompleteSpace (ActualFillingClosedHolderJet S α) :=
  (actualFilling_topological_test_kernel_isClosed
    (actualFillingLocalHolderOrderTests (S:=S) α)).completeSpace_coe

variable {B ι : Type*} [TopologicalSpace B] [Fintype ι]

instance actualFilling_normalized_holder_domain_complete
    (A : ActualFillingHolderAtlas B ι) (α : ℝ) (x : B) :
    CompleteSpace (ActualFillingNormalizedHolderDomain A α x) :=
  (actualFilling_topological_test_kernel_isClosed (actualFillingHolderAtlasOrderTwoTest A α x)).completeSpace_coe

instance actualFilling_normalized_holder_range_complete
    (A : ActualFillingHolderAtlas B ι) (α : ℝ) (mean : (B→ᵇℝ)→L[ℝ]ℝ) :
    CompleteSpace (ActualFillingNormalizedHolderRange A α mean) :=
  (actualFilling_topological_test_kernel_isClosed (actualFillingHolderAtlasOrderZeroTest A α mean)).completeSpace_coe

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_closed_local_holder_complete
#print axioms EMClassification.Tod4.actualFilling_normalized_holder_domain_complete
#print axioms EMClassification.Tod4.actualFilling_normalized_holder_range_complete