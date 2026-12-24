import integration_tod3.SpinActualFullSignedOverlapLift
import integration_tod3.RestActualSpatialTwoformCofactor
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! The true doubled metric charts themselves define the differentiable
manifold of the cutoff, Stokes and Dirac tests. Smoothness of their
actual mixed changes gives the global manifold and all inverse-chart
and cutoff compatibility facts without a second smooth structure. -/
namespace EMClassification.Tod3.SpinClifford
open Set Function Tod4 RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {M : Type*} [TopologicalSpace M]

@[instance_reducible] def ActualSpatialMetricAtlas.actualSamePhysicalChartedSpace
    (A : ActualSpatialMetricAtlas M) : ChartedSpace SpaceModel M where
  atlas := range A.chart
  chartAt := A.chart
  mem_chart_source := A.memSource
  chart_mem_atlas := fun p=>⟨p,rfl⟩

theorem ActualSpatialMetricAtlas.actual_genuine_smooth_overlap_point_reads_give_all_written_open_overlap_smoothness
    (A : ActualSpatialMetricAtlas M)
    (tr : ∀ p q x,x∈(A.chart p).source→x∈(A.chart q).source→ContDiffAt ℝ ∞ (A.transition p q) (A.chart p x)) :
    ∀ p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q) := by
  intro p q y hy
  let x := (A.chart p).symm y
  have v := tr p q x ((A.chart p).map_target hy.1) hy.2
  change ContDiffAt ℝ ∞ (A.transition p q) (A.chart p ((A.chart p).symm y)) at v
  rw [(A.chart p).right_inv hy.1] at v
  exact v.contDiffWithinAt

theorem ActualSpatialMetricAtlas.actual_same_physical_charts_make_the_genuine_smooth_manifold
    (A : ActualSpatialMetricAtlas M)
    (tr : ∀ p q x,x∈(A.chart p).source→x∈(A.chart q).source→ContDiffAt ℝ ∞ (A.transition p q) (A.chart p x)) :
    letI : ChartedSpace SpaceModel M := A.actualSamePhysicalChartedSpace
    IsManifold CutModel ∞ M := by
  let : ChartedSpace SpaceModel M := A.actualSamePhysicalChartedSpace
  apply isManifold_of_contDiffOn CutModel ∞ M
  intro e f he hf
  change e∈range A.chart at he
  change f∈range A.chart at hf
  obtain ⟨p,rfl⟩ := he
  obtain ⟨q,rfl⟩ := hf
  have H := A.actual_genuine_smooth_overlap_point_reads_give_all_written_open_overlap_smoothness tr p q
  change ContDiffOn ℝ ∞ (⇑(A.chart q) ∘ ⇑(A.chart p).symm)
    ((A.chart p).target ∩ (A.chart p).symm ⁻¹' (A.chart q).source) at H
  simpa [CutModel,OpenPartialHomeomorph.trans_source] using H

theorem ActualSpatialMetricAtlas.actual_the_same_doubled_manifold_supplies_the_real_chart_inverses_and_cutoff_compatibility_without_a_new_atlas
    (A : ActualSpatialMetricAtlas M)
    (tr : ∀ p q x,x∈(A.chart p).source→x∈(A.chart q).source→ContDiffAt ℝ ∞ (A.transition p q) (A.chart p x)) :
    letI : ChartedSpace SpaceModel M := A.actualSamePhysicalChartedSpace
    IsManifold CutModel ∞ M ∧
      (∀ p,ContMDiffOn CutModel CutModel ∞ (A.chart p).symm (A.chart p).target) ∧
      (∀ φ : M→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ φ → restActualSpatialWrittenSmooth A φ) := by
  let : ChartedSpace SpaceModel M := A.actualSamePhysicalChartedSpace
  let : IsManifold CutModel ∞ M := A.actual_same_physical_charts_make_the_genuine_smooth_manifold tr
  have ei (p : M) : ContMDiffOn CutModel CutModel ∞ (A.chart p).symm (A.chart p).target :=
    contMDiffOn_chart_symm (I:=CutModel) (x:=p)
  exact ⟨inferInstance,ei,rest_actual_native_global_cutoffs_compatible A ei⟩

#print axioms ActualSpatialMetricAtlas.actual_same_physical_charts_make_the_genuine_smooth_manifold
#print axioms ActualSpatialMetricAtlas.actual_the_same_doubled_manifold_supplies_the_real_chart_inverses_and_cutoff_compatibility_without_a_new_atlas
end
end EMClassification.Tod3.SpinClifford
