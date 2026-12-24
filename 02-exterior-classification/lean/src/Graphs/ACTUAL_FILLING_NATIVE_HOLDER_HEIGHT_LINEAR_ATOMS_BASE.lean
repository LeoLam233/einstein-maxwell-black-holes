import TOD4_GRAPH_ACTUAL_FILLING_HOLDER_CARRIER_SAME_FIRST_SECOND_READS_R2
import TOD4_GRAPH_ACTUAL_FILLING_HOLDER_TRUE_BANACH_R2

/-! In the true graph chart the slope and its space derivative
are the continuous linear projections of the same normalized
height. The Hessian order is explicit so the subsequent
differentiated pressure is not fed a transposed placeholder. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace ContinuousLinearMap
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators BoundedContinuousFunction
noncomputable section
variable {B ι : Type*} [TopologicalSpace B]

def actualFillingNativeGlobalJetChart
    (A : ActualFillingHolderAtlas B ι) (α : ℝ) (x₀ : B) (i : ι) :
    ActualFillingNormalizedHolderDomain A α x₀ →L[ℝ] ActualFillingLocalHolderJet (A.core i) α :=
  (actualFillingTopologicalTestKernel (actualFillingLocalHolderOrderTests (S:=A.core i) α)).subtypeL.comp
    ((ContinuousLinearMap.proj i :
       (∀ j,ActualFillingClosedHolderJet (A.core j) α) →L[ℝ] ActualFillingClosedHolderJet (A.core i) α).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp
        ((actualFillingTopologicalTestKernel (actualFillingHolderAtlasOrderTwoTest A α x₀)).subtypeL)))

def actualFillingNativeGlobalSlopeSlot
    (A : ActualFillingHolderAtlas B ι) (α : ℝ) (x₀ : B) (i : ι) (j : Ix3) :
    (ℝ×ActualFillingNormalizedHolderDomain A α x₀) →L[ℝ] actualGraphHolderSubmodule (A.core i) α :=
  (actualFillingLocalHolderFirst (A.core i) α j).comp
    ((actualFillingNativeGlobalJetChart A α x₀ i).comp (ContinuousLinearMap.snd ℝ _ _))

def actualFillingNativeGlobalSlopeAxisSlot
    (A : ActualFillingHolderAtlas B ι) (α : ℝ) (x₀ : B) (i : ι) (k j : Ix3) :
    (ℝ×ActualFillingNormalizedHolderDomain A α x₀) →L[ℝ] actualGraphHolderSubmodule (A.core i) α :=
  (actualFillingLocalHolderSecond (A.core i) α j k).comp
    ((actualFillingNativeGlobalJetChart A α x₀ i).comp (ContinuousLinearMap.snd ℝ _ _))

theorem actualFilling_native_global_slope_reads_same_true_chart_jet
    (A : ActualFillingHolderAtlas B ι) (α : ℝ) (α₀ : 0<α) (x₀ : B) (i : ι)
    (u : ℝ×ActualFillingNormalizedHolderDomain A α x₀) (y : SpaceModel)
    (Y : y∈interior (A.core i)) :
    let v := u.2.val.1∘(A.chart i).symm
    (∀ j,(actualFillingNativeGlobalSlopeSlot A α x₀ i j u).val.1 ⟨y,interior_subset Y⟩=
      graphDir (endUnitAxis j) v y) ∧
    ∀ k j,(actualFillingNativeGlobalSlopeAxisSlot A α x₀ i k j u).val.1 ⟨y,interior_subset Y⟩=
      graphCoreHessian v y k j := by
  have h := actualFilling_true_first_second_rows_of_same_normalized_holder_chart A α α₀ x₀ u.2 i y Y
  exact ⟨fun j=>(h.1 j).symm,fun k j=>(h.2 k j).symm⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_global_slope_reads_same_true_chart_jet
