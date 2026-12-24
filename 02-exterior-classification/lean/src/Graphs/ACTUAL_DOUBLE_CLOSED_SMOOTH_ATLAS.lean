import TOD4_GRAPH_ACTUAL_DOUBLE_PRODUCT_OVERLAP_R2
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! Unchanged interior and signed terminal coordinates give an
ordinary closed smooth atlas on the *same* double. This bridge
only repackages smooth overlap proofs of the actual local maps;
it does not choose a new gluing map at the seam. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace
open scoped Topology Manifold ContDiff
noncomputable section
variable {B U E : Type*} [TopologicalSpace B]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

structure ActualPhysicalDoubleChartCover (d : B→ℝ) (U : Type*) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  chart : U→OpenPartialHomeomorph (ActualFillingDouble d) F
  cover : ∀ z,∃ i,z∈(chart i).source
  transition : ∀ i j,ContDiffOn ℝ ∞ ((chart i).symm.trans (chart j))
    ((chart i).symm.trans (chart j)).source

def ActualPhysicalDoubleChartCover.index (d : B→ℝ)
    (C : ActualPhysicalDoubleChartCover d U E) (z : ActualFillingDouble d) : U :=
  Classical.choose (C.cover z)

@[instance_reducible] def ActualPhysicalDoubleChartCover.sameChartedSpace (d : B→ℝ)
    (C : ActualPhysicalDoubleChartCover d U E) :
    ChartedSpace E (ActualFillingDouble d) where
  atlas := range C.chart
  chartAt := fun z=>C.chart (C.index d z)
  mem_chart_source z := Classical.choose_spec (C.cover z)
  chart_mem_atlas z := ⟨C.index d z,rfl⟩

theorem ActualPhysicalDoubleChartCover.sameDoubleIsManifold (d : B→ℝ)
    (C : ActualPhysicalDoubleChartCover d U E) :
    let _ : ChartedSpace E (ActualFillingDouble d) := C.sameChartedSpace d
    IsManifold (modelWithCornersSelf ℝ E) ∞ (ActualFillingDouble d) := by
  let _ : ChartedSpace E (ActualFillingDouble d) := C.sameChartedSpace d
  apply isManifold_of_contDiffOn (modelWithCornersSelf ℝ E) ∞ (ActualFillingDouble d)
  intro e f he hf
  change e∈range C.chart at he
  change f∈range C.chart at hf
  obtain ⟨i,rfl⟩ := he
  obtain ⟨j,rfl⟩ := hf
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,
    Function.id_comp,Function.comp_id,range_id,preimage_id,inter_univ] using C.transition i j

theorem ActualPhysicalDoubleChartCover.sameDoubleClosedConnectedSmooth (d : B→ℝ)
    [CompactSpace B] [ConnectedSpace B] [T2Space B] [SecondCountableTopology B]
    (D : Continuous d) (J : {x|d x=0}.Nonempty) (C : ActualPhysicalDoubleChartCover d U E) :
    let _ : ChartedSpace E (ActualFillingDouble d) := C.sameChartedSpace d
    CompactSpace (ActualFillingDouble d) ∧ ConnectedSpace (ActualFillingDouble d) ∧
      T2Space (ActualFillingDouble d) ∧ SecondCountableTopology (ActualFillingDouble d) ∧
      IsManifold (modelWithCornersSelf ℝ E) ∞ (ActualFillingDouble d) :=
  ⟨actualFillingDouble_compact d D,actualFillingDouble_connected d D J,
    inferInstance,inferInstance,C.sameDoubleIsManifold d⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.ActualPhysicalDoubleChartCover.sameChartedSpace
#print axioms EMClassification.Tod4.ActualPhysicalDoubleChartCover.sameDoubleClosedConnectedSmooth
