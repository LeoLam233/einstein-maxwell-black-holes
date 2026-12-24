import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_SOLVER_SEQUENCE_FROM_PREPARED
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_ALL_APPROXIMATE_PHYSICAL_HEIGHTS_CLOSE_R3
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_SAME_CHART_LINEAR_LOAD_DEFINITION

/-! Take the limit of the actual resolved native sequence.
Use the true original graph equation to specify the result,
and keep the same physical Hilbert inverse as extra data. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Metric Matrix
open EMClassification.Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction ENNReal
noncomputable section
variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B] [CompactSpace B]

/- The predicate avoids generating auxiliary field projections
for a proof-irrelevant solution receipt. -/
def ActualNativePreparedLinearSolution
    (A H : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume] (w : B→ℝ) (α : ℝ)
    (J : ActualFillingPreparedPhysicalSchauderCover A H w α)
    (K : ActualFillingSmoothPhysicalSolver A H w) (x₀ : B) (f : B→ᵇℝ) (C : ℝ) : Prop :=
  ∃ height : ActualFillingNormalizedHolderDomain J.core α x₀,
    (∀ x,|height.val.1 x|≤C) ∧
    actualFillingSubtractPhysicalMean A.volume height.val.1=ᵐ[A.volume]
      ((K.inverse ((actualFilling_boundedContinuous_physical_memLp A.volume f).toLp f)):B→ℝ) ∧
    ActualFillingSameChartLinearLoad J.core
      (fun i=>actualFillingNativeWrittenPrincipal A H w i.val)
      (fun i=>actualFillingNativeWrittenDrift A H w i.val)
      (fun i=>actualHorizontalChartDensity (A.metric i.val)) height.val.1 f

set_option maxHeartbeats 2300000 in
omit [CompactSpace B] in
theorem actualFilling_close_true_prepared_sequence_with_same_native_inverse
    (A H : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume] (w : B→ℝ) (α : ℝ) (α₀ : 0<α)
    (J : ActualFillingPreparedPhysicalSchauderCover A H w α)
    (K : ActualFillingSmoothPhysicalSolver A H w) (x₀ : B) (f : B→ᵇℝ)
    (S C : ℝ) (S₀ : 0≤S) (C₀ : 0≤C) (Z : ActualFillingNativeClosedSequence A H w α J K f S C) :
    ActualNativePreparedLinearSolution A H w α J K x₀ f (2*C) := by
  have coreCompact (i : J.N) : IsCompact (J.core.core i) := by
    obtain ⟨r,_,_,hr⟩ := J.coreRadius i
    rw [hr]
    exact isCompact_closedBall _ _
  have vol : 0<A.volume.real univ := ENNReal.toReal_pos
    (actualGraph_physical_atlas_open_positive A univ isOpen_univ univ_nonempty).ne'
    (measure_ne_top _ _)
  have limit := actualFilling_close_compact_Holder_inverse_from_same_smooth_heights
    A J.core coreCompact x₀ α C α₀ C₀
    (fun i=>actualFillingNativeWrittenPrincipal A H w i.val)
    (fun i=>actualFillingNativeWrittenDrift A H w i.val)
    (fun i=>actualHorizontalChartDensity (A.metric i.val)) K.inverse Z.F f Z.uniformLoad Z.mem
    S S₀ Z.boundedLoad Z.boundedF Z.u Z.zeroMean Z.sameInverse Z.boundedHeight Z.C2
    Z.holderHeight Z.holderGradient Z.holderHessian Z.sameEquation vol
  obtain ⟨v,vB,vV,vQ⟩ := limit
  exact ⟨v,vB,vV,vQ⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_close_true_prepared_sequence_with_same_native_inverse