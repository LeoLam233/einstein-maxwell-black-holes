import TOD4_GRAPH_ACTUAL_FILLING_PARTITION_COMPACT_BUFFER
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_ZERO_GRADIENT_PATCH_R11
import TOD4_GRAPH_ACTUAL_FILLING_PHYSICAL_KERNEL_LOCAL_CONSTANTS_R3

/-! The native mean-zero Hilbert graph has no nonzero zero-gradient
element. The actual chart kernel is produced from its own core. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open EMClassification.Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators ENNReal
noncomputable section
variable {B ι : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [IsManifold CutModel ∞ B] [MeasurableSpace B] [BorelSpace B] [T2Space B]
  [Nonempty B] [SecondCountableTopology B] [PreconnectedSpace B] [CompactSpace B] [Fintype ι]

omit [IsManifold CutModel ∞ B] in
theorem actualFilling_native_closed_mean_zero_kernel_is_trivial
    (A : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume] (p : ι→B)
    (he : ∀ j,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart (p j)).symm (A.chart (p j)).target)
    (β : ι→B→ℝ) (βC : ∀ j,Continuous (β j))
    (βS : ∀ j,tsupport (β j)⊆(A.chart (p j)).source) (one : ∀ y,∑ j,(β j y)^2=1)
    (U : StationaryGraphCompleted
      (actualFillingNativeSmoothVariationalCore A.volume (fun j=>A.chart (p j)) he β βC βS))
    (Z : stationaryGraphCompleteGradient
      (actualFillingNativeSmoothVariationalCore A.volume (fun j=>A.chart (p j)) he β βC βS) U=0) :
    U=0 := by
  let _ : LocallyCompactSpace B := ChartedSpace.locallyCompactSpace SpaceModel B
  let D := actualFillingNativeSmoothVariationalCore A.volume (fun j=>A.chart (p j)) he β βC βS
  apply actualFilling_physical_completed_gradient_kernel_from_local_constants A D
    (fun w hw=>actualFilling_native_core_scalar_has_actual_zero_mean A.volume
     (fun j=>A.chart (p j)) he β βC βS w hw) U Z
  intro x
  obtain ⟨k,O,K,xs,Kc,Kn,Ks,OT,Ox,bZ⟩ := actualFilling_same_partition_chart_has_compact_buffer A p β βC βS one x
  exact actualFilling_native_zero_gradient_local_const_on_real_patch A p he β βC βS k x xs O K
    Kc Kn Ks OT Ox bZ U Z

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_closed_mean_zero_kernel_is_trivial