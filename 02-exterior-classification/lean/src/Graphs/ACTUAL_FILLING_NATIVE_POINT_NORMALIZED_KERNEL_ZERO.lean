import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_C2_ZERO_KERNEL_PHYSICAL_STOKES_R4

/-! Point normalize the true C² physical kernel before lifting it
to any large-Hölder carrier. This keeps the geometry and the
continuity proof independent of elaborating the product norm. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Metric Matrix
open EMClassification.Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction ENNReal
noncomputable section
variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [IsManifold CutModel ∞ B] [T2Space B] [MeasurableSpace B] [BorelSpace B]
  [Nonempty B] [SecondCountableTopology B] [CompactSpace B] [PreconnectedSpace B]

set_option maxHeartbeats 1500000 in
theorem actualFilling_same_physical_current_zero_point_normalized_height
    (A H : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume] (HC : ∀ p,H.chart p=A.chart p)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (TC : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
      ContDiffAt ℝ 2 (A.transition p q) (A.chart p x))
    (w u : B→ℝ) (W : ContMDiff CutModel 𝓘(ℝ) ∞ w) (U : ContMDiff CutModel 𝓘(ℝ) 2 u)
    (w₀ : ∀ x,0<w x)
    (ell : ∀ p y,y∈(A.chart p).target→∀ v : SpaceModel,v≠0→
      0<(∑ i : Ix3,∑ j : Ix3,((H.metric p y)⁻¹) i j*v j*v i))
    (eq : (actualFillingNativeC2LinearCurrent A H HC he TC w u W U).samePhysicalDiv=0)
    (x₀ : B) (u₀ : u x₀=0) : ∀ x,u x=0 := by
  intro x
  exact (actualFilling_same_C2_linear_current_kernel_is_constant_on_connected_physical_base A H HC he TC w u W U
    w₀ ell eq x₀ x).trans u₀

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_same_physical_current_zero_point_normalized_height