import TOD4_GRAPH_ACTUAL_FILLING_PURE_CURRENT_WRITTEN_READ_R5
import TOD4_GRAPH_ACTUAL_CLOSED_FILLING_SMOOTH_PARTITION_R2

/-! The actual divergence of the pure physical chart current has
zero mean for the fixed original filling volume. The proof uses
the genuine smooth partition and true coordinate flux; the
nonlinear graph can therefore land in a fixed mean-zero target. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open EMClassification.Tod3.SwitchedFlux EMClassification.Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B] [IsManifold CutModel ∞ B]
  [T2Space B] [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B] [CompactSpace B]

theorem actualFilling_physical_pure_current_fixed_mean_zero
    (A : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume]
    (W : ActualWrittenSwitchedField A) (zeroE : ∀ p,W.E p=0)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target) :
    Integrable W.readIntrinsic A.volume ∧ (∫ x,W.readIntrinsic x ∂A.volume)=0 := by
  classical
  obtain ⟨χ,P,H,S⟩ := actualGraph_closed_filling_finite_smooth_partition
    (fun p=>(A.chart p).source) (fun p=>(A.chart p).open_source) A.memSource
  have C (x p : B) (hp : p∈P) :
      DifferentiableAt ℝ (χ p ∘ (A.chart x).symm) (A.chart x x) := by
    let e := A.chart x
    have y := e.map_source (A.memSource x)
    exact ((actualFilling_written_scalar_smooth_on_same_chart e (he x) (χ p) (H p hp).1).contDiffAt
      (e.open_target.mem_nhds y)).differentiableAt (by simp)
  have equality : (fun x=>∑ p∈P,W.physicalWeightedAt (χ p) x)=W.readIntrinsic := by
    funext x
    exact actual_native_physically_partitioned_switch_cancels W P χ x
      (C x) (Eventually.of_forall S)
  have I (p : B) (hp : p∈P) := actualFilling_actual_pure_cutoff_has_zero_mean A W zeroE he p
    (χ p) (H p hp).1 (H p hp).2.1 (H p hp).2.2.1
  constructor
  · rw [←equality]
    exact integrable_finsetSum _ (fun p hp=>(I p hp).1)
  · rw [←equality,integral_finsetSum _ (fun p hp=>(I p hp).1)]
    exact Finset.sum_eq_zero (fun p hp=>(I p hp).2)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_physical_pure_current_fixed_mean_zero