import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_PHYSICAL_HEIGHT_JET_FAMILIES_R2
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_HOLDER_WRITTEN_RESIDUAL_IS_ACTUAL_R2
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_HOLDER_POSITIVE_COMPACT_MARGIN_R2

/-! Given the actual C² atom read on a core, the nonlinear
polynomial and one smooth function of positive pressure yield
the strict local residual in the same Hölder carrier. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Matrix Metric ContinuousLinearMap
open EMClassification.Tod3.SpinClifford EMClassification.Tod3.SpinWeak EMClassification.Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction
noncomputable section
variable {B X E : Type*} [TopologicalSpace B]
  [MetricSpace X] [CompactSpace X] [Nonempty X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 2400000 in
theorem actualFilling_native_Holder_same_pressure_and_physical_values_give_strict_meancurrent_row
    (A : ActualSpatialMetricAtlas B) (q : B)
    (v : X→SpaceModel) (W : Set X) (inside : ∀ x∈W,v x∈(A.chart q).target)
    (α : ℝ) (α₀ : 0<α) (z : E)
    (a : ActualFillingPhysicalJetAtom→E→actualGraphHolderSubmodule X α)
    (aS : ∀ j,ActualFillingHasStrictHolderDerivative α z (a j))
    (P : ∀ x : X,0<((actualFillingPhysicalPressurePoly (X:=X) α).eval α (fun j=>a j z)).val.1 x)
    (ρ : actualGraphHolderSubmodule X α)
    (ρR : ∀ x∈W,ρ.val.1 x=(actualHorizontalChartDensity (A.metric q) (v x))⁻¹)
    (G : E→ActualFillingC2RegisteredGraphData A)
    (R : ∀ᶠ y in 𝓝 z,∀ x∈W,∀ j,
      (a j y).val.1 x=actualFillingWrittenGraphAtom ((G y).G q) ((G y).slope q) ((G y).read q) j (v x)) :
    ∃ F : E→actualGraphHolderSubmodule X α,
      ActualFillingHasStrictHolderDerivative α z F ∧
      ∀ᶠ y in 𝓝 z,∀ x∈W,(F y).val.1 x=(G y).residual ((A.chart q).symm (v x)) := by
  let pv := (actualFillingPhysicalPressurePoly (X:=X) α).eval α (fun j=>a j z)
  obtain ⟨d,M,η,d₀,η₀,box⟩ := actualFilling_positive_Holder_on_same_compact_core_supplies_box α pv P
  let σ := actualFillingHolderLiteral (X:=X) α (-(1/2:ℝ))
  obtain ⟨F,FD,Fread⟩ := actualFilling_local_Holder_residual_strict_from_same_physical_atoms
    α α₀ z d M η d₀ η₀ a aS ρ σ (actualFillingHolderLiteral_same_value α (-(1/2:ℝ))) box
  refine ⟨F,FD,?_⟩
  filter_upwards [Fread,R] with y FY RY
  intro x X
  have r := actualFilling_Holder_polynomial_residual_reads_same_chart_divergence α A (G y)
    q (v x) (inside x X) x (fun j=>a j y) (RY x X)
  rw [FY x,ρR x X,r]
  simp only [div_eq_mul_inv,mul_comm]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_Holder_same_pressure_and_physical_values_give_strict_meancurrent_row
