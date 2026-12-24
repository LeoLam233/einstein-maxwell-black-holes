import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_HOLDER_ACTUAL_PRESSURE_JETS_R4
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_HOLDER_HEIGHT_LINEAR_ATOMS_BASE
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_HOLDER_PARAMETER_QUADRATIC_R4
import TOD4_GRAPH_ACTUAL_FILLING_HOLDER_TRUE_NORMED_R2

/-! The true finite residual atoms are either fixed chart coefficients
(or their exact ADM parameter quadratics) or bounded linear reads
of the original height's first and second chart derivatives. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace ContinuousLinearMap
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology BigOperators BoundedContinuousFunction
noncomputable section
variable {B ι : Type*} [TopologicalSpace B] [Fintype ι]

def actualFillingHolderLiteral {X : Type*} [MetricSpace X] (α a : ℝ) : actualGraphHolderSubmodule X α :=
  actualGraphHolderBundle α (fun _=>a) continuous_const |a| 0
    (fun _=>le_rfl) (fun _ _=>by rw [sub_self,abs_zero,zero_mul])

theorem actualFillingHolderLiteral_same_value {X : Type*} [MetricSpace X] (α a : ℝ) (x : X) :
    (actualFillingHolderLiteral α a).val.1 x=a := rfl

structure ActualFillingHolderCoefficientJets (S : Set SpaceModel) (α : ℝ) where
  inv : Ix4→Ix4→Ix3→actualGraphHolderSubmodule S α
  invAxis : Ix3→Ix4→Ix4→Ix3→actualGraphHolderSubmodule S α
  volume : actualGraphHolderSubmodule S α
  volumeAxis : Ix3→actualGraphHolderSubmodule S α

def actualFillingHolderSamePhysicalAtoms
    (T : ActualFillingHolderAtlas B ι) (α : ℝ) (x₀ : B) (i : ι)
    (A : ActualFillingHolderCoefficientJets (T.core i) α)
    (a : ActualFillingPhysicalJetAtom) (u : ℝ×ActualFillingNormalizedHolderDomain T α x₀) :
    actualGraphHolderSubmodule (T.core i) α :=
  match a with
  | .literal v => actualFillingHolderLiteral α v
  | .inv j k => actualFillingHolderParameterQuadratic α (A.inv j k 0) (A.inv j k 1) (A.inv j k 2) u
  | .invAxis l j k => actualFillingHolderParameterQuadratic α
      (A.invAxis l j k 0) (A.invAxis l j k 1) (A.invAxis l j k 2) u
  | .sqrtVolume => A.volume
  | .volumeAxis j => A.volumeAxis j
  | .slope j => actualFillingNativeGlobalSlopeSlot T α x₀ i j u
  | .slopeAxis k j => actualFillingNativeGlobalSlopeAxisSlot T α x₀ i k j u

set_option maxHeartbeats 1900000 in
theorem actualFilling_Holder_atoms_of_same_filling_are_strict_after_physical_writing
    (T : ActualFillingHolderAtlas B ι) (α : ℝ) (x₀ : B) (i : ι)
    (A : ActualFillingHolderCoefficientJets (T.core i) α)
    (u : ℝ×ActualFillingNormalizedHolderDomain T α x₀)
    (a : ActualFillingPhysicalJetAtom) :
    ActualFillingHasStrictHolderDerivative α u (actualFillingHolderSamePhysicalAtoms T α x₀ i A a) := by
  cases a with
  | literal c => exact ⟨0,hasStrictFDerivAt_const (actualFillingHolderLiteral α c) u⟩
  | inv j k => exact actualFilling_Holder_parameter_quadratic_is_strict α _ _ _ u
  | invAxis l j k => exact actualFilling_Holder_parameter_quadratic_is_strict α _ _ _ u
  | sqrtVolume => exact ⟨0,hasStrictFDerivAt_const A.volume u⟩
  | volumeAxis j => exact ⟨0,hasStrictFDerivAt_const (A.volumeAxis j) u⟩
  | slope j => exact ⟨_,(actualFillingNativeGlobalSlopeSlot T α x₀ i j).hasStrictFDerivAt⟩
  | slopeAxis k j => exact ⟨_,(actualFillingNativeGlobalSlopeAxisSlot T α x₀ i k j).hasStrictFDerivAt⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_Holder_atoms_of_same_filling_are_strict_after_physical_writing