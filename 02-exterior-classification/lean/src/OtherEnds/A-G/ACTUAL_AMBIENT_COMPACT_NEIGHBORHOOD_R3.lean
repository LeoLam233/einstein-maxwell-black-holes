import TOD6_ACTUAL_CUTOFF_COMPACT_SET_R2
import Mathlib.Topology.MetricSpace.ProperSpace
open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

/-- A small ordinary closed coordinate ball supplies a compact
neighborhood inside the same ambient admissible chart and open set. -/
theorem other_end_actual_ambient_compact_neighborhood_in_original_open
    (p : M) (O : Set M) (hO : IsOpen O) (hp : p ∈ O) :
    ∃ K : Set M, IsCompact K ∧ K ∈ 𝓝 p ∧ K ⊆ O := by
  let e := extChartAt STModel p
  let z := e p
  have hpS : p ∈ e.source := mem_extChartAt_source p
  have hz : z ∈ e.target := e.map_source hpS
  have hInv : e.symm z = p := e.left_inv hpS
  have hCont := (continuousOn_extChartAt_symm p).continuousAt
    ((isOpen_extChartAt_target p).mem_nhds hz)
  have hLim : Tendsto e.symm (𝓝 z) (𝓝 p) := hInv ▸ hCont.tendsto
  have hQ : e.target ∩ (e.symm ⁻¹' O) ∈ 𝓝 z :=
    inter_mem ((isOpen_extChartAt_target p).mem_nhds hz) (hLim (hO.mem_nhds hp))
  obtain ⟨r,hr,hrO⟩ := Metric.mem_nhds_iff.mp hQ
  let C := closedBall z (r/2)
  have hCS : C ⊆ ball z r := closedBall_subset_ball (by linarith)
  have hCC : IsCompact C := isCompact_closedBall _ _
  have hCt : C ⊆ e.target := fun _ hy => (hrO (hCS hy)).1
  let K := e.symm '' C
  refine ⟨K,hCC.image_of_continuousOn ((continuousOn_extChartAt_symm p).mono hCt),?_,?_⟩
  · have heCont := (continuousOn_extChartAt p).continuousAt
      ((isOpen_extChartAt_source p).mem_nhds hpS)
    have hN : C ∈ 𝓝 z := closedBall_mem_nhds _ (half_pos hr)
    filter_upwards [(isOpen_extChartAt_source p).eventually_mem hpS, heCont.tendsto hN] with q hqs hqC
    exact ⟨e q,hqC,e.left_inv hqs⟩
  · rintro q ⟨y,hy,rfl⟩
    exact (hrO (hCS hy)).2

end
end EMClassification
#print axioms EMClassification.other_end_actual_ambient_compact_neighborhood_in_original_open
