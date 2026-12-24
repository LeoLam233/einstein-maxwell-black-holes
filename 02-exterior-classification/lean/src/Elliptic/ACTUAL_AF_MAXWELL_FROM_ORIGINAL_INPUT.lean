import TOD4_ACTUAL_AF_MAXWELL_FULL_NORMALIZATION
import TOD2_NORM_ORIGINAL_KILLING_ROWS_UNIFORM_R2

/-! Actual unrescaled original AF Killing bound supplies both decaying physical Maxwell primitives. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology Manifold ContDiff
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem actualOriginalMaxwell_normalized_from_original_input
    (H : ClassificationInput (M:=M) (S:=S)) :
    ∃ x₀ : SpaceModel, ∃ _hx : H.R<‖x₀‖, ∃ p₀ : H.outside, p₀.val=H.tailSweep (0,x₀) ∧
      ∃ o : ActualOrientationOn H.outside,
        0 < o.sign p₀.val (extChartAt STModel p₀.val p₀.val)*
          (writtenCoordMatrix (originalEndWrittenFrame H p₀.val 0 x₀)).det ∧
        ∃ R > 0,∃ C > 0,∃ a b : M → ℝ,
          (∀ y ∈ H.outside,HasMFDerivAt STModel RModel a y (H.F y (H.T y))) ∧
          (∀ y ∈ H.outside,HasMFDerivAt STModel RModel b y (actualOrientedDual o H.g H.F y (H.T y))) ∧
          (∀ y ∈ H.outside,∀ t : ℝ,a (H.flow.eval t y)=a y ∧ b (H.flow.eval t y)=b y) ∧
          ∀ x : SpaceModel,max (2*R) (R+1)<‖x‖ →
            ‖a (H.selectedEnd.ι x)‖ ≤ originalPotentialPrice C (H.selectedEnd.exponent/2)*‖x‖^(-H.selectedEnd.exponent/2:ℝ) ∧
            ‖b (H.selectedEnd.ι x)‖ ≤ originalPotentialPrice C (H.selectedEnd.exponent/2)*‖x‖^(-H.selectedEnd.exponent/2:ℝ) := by
  obtain ⟨R,_,C,hC,hT⟩ := H.norm_original_Killing_component_uniform_bound
  exact actualOriginalMaxwell_normalized_from_same_Killing H R C hC hT

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualOriginalMaxwell_normalized_from_original_input