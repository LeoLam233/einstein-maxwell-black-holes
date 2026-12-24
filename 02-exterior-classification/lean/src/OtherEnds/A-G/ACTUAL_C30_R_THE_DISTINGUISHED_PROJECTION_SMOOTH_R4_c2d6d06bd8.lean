import TOD6_OTHER_END_ACTUAL_C30R_EVERY_TRUE_INTERIOR_WRITTEN_POINT_OF_THE_DISTINGUISHED_ORIGINAL_SECTION_HAS_A_REAL_SMOOTH_SUBSPACE_SOURCE_CHART_WITH_THE_MATERIAL_INCLUSION_AN_IMMERSION_ON_ITS_ENTIRE_TARGET_R5
import DOC_ACTUAL_FLOWBOX_SMOOTH_PRODUCT
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

open Tod4
/-- This data lives on the actual section, equipped with its original subtype
topology. It includes the physical writer and reader on the entire open
intrinsic chart, not just the three derivatives at its preferred center. -/
structure ActualOriginalSectionPhysicalChartData {H:ClassificationInput (M:=M) (S:=S)}
    (G:Set H.outside)(p:G) where
  chart : OpenPartialHomeomorph G SpaceModel
  center : p∈chart.source
  ambient : M
  read : M→SpaceModel
  writer : SpaceModel→M
  nativeRead : ∀x:G,chart x=read x.val.val
  readSmooth : ∀x∈chart.source,x.val.val∈(extChartAt STModel ambient).source ∧
    ContMDiffAt STModel CutModel ∞ read x.val.val
  writeSmooth : ∀y∈chart.target,(chart.symm y).val.val=writer y ∧ writer y∈(extChartAt STModel ambient).source ∧
    ContMDiffAt CutModel STModel ∞ writer y ∧ Injective (fderiv ℝ ((extChartAt STModel ambient)∘writer) y)∧
    (read∘writer)=ᶠ[𝓝 y] id

variable {H:ClassificationInput (M:=M) (S:=S)}{G:Set H.outside}
def ActualOriginalSectionPhysicalChartData.nativeManifoldAtlas
    (A:∀p:G,ActualOriginalSectionPhysicalChartData G p):ChartedSpace SpaceModel G where
  atlas:=range (fun p=>(A p).chart)
  chartAt:=fun p=>(A p).chart
  mem_chart_source:=fun p=>(A p).center
  chart_mem_atlas:=fun p=>⟨p,rfl⟩

theorem ActualOriginalSectionPhysicalChartData.transition_is_smooth_at_every_point_of_its_entire_true_overlap
    {p q:G}(A:ActualOriginalSectionPhysicalChartData G p)(B:ActualOriginalSectionPhysicalChartData G q):
    let F:=A.chart.symm.trans B.chart
    ∀x∈F.source,ContDiffAt ℝ ∞ F x:=by
  intro F x h
  have ax:x∈A.chart.target:=h.1
  have bx:A.chart.symm x∈B.chart.source:=h.2
  have b:=B.readSmooth _ bx
  have j:=A.writeSmooth x ax
  have bs:ContMDiffAt STModel CutModel ∞ B.read (A.writer x):=j.1 ▸ b.2
  have atx:ContDiffAt ℝ ∞ (B.read∘A.writer) x:=contMDiffAt_iff_contDiffAt.mp (bs.comp x j.2.2.1)
  apply atx.congr_of_eventuallyEq
  filter_upwards [A.chart.open_target.eventually_mem ax] with z hz
  exact (B.nativeRead _).trans (congrArg B.read (A.writeSmooth z hz).1)

theorem actualSection_the_intrinsic_subspace_is_a_real_smooth_three_manifold_and_its_physical_inclusion_and_stationary_projection_are_both_smooth
    (all:∀p:G,ActualS1InteriorWrittenSectionGerm H G p.val):
    ∃A:∀p:G,ActualOriginalSectionPhysicalChartData G p,
      letI : ChartedSpace SpaceModel G:=ActualOriginalSectionPhysicalChartData.nativeManifoldAtlas A
      letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
      IsManifold CutModel ∞ G ∧ ContMDiff CutModel STModel ∞ (fun x:G=>x.val.val)∧
        ContMDiff CutModel CutModel ∞ (fun x:G=>H.actualOrbitProjection x.val):=by
  classical
  have cells(p:G):Nonempty (ActualOriginalSectionPhysicalChartData G p):=by
    obtain ⟨c,m,R,j,ctr,rd,rS,wS⟩:=actualInteriorWrittenSectionGerm_owns_a_whole_intrinsic_open_subspace_chart_whose_true_physical_writer_is_immersed_and_whose_inverse_is_an_ambient_smooth_function p (all p)
    exact ⟨⟨c,ctr,m,R,j,rd,rS,wS⟩⟩
  let A:=fun p:G=>Classical.choice (cells p)
  refine ⟨A,?_⟩
  let _ : ChartedSpace SpaceModel G:=ActualOriginalSectionPhysicalChartData.nativeManifoldAtlas A
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  let _ : IsManifold CutModel ∞ (OrbitSpace H.flow H.outside):=H.actualOrbitIsManifold
  have smooth:IsManifold CutModel ∞ G:=by
    apply isManifold_of_contDiffOn CutModel ∞ G
    intro e f eA fA
    change e∈range (fun p=>(A p).chart) at eA
    change f∈range (fun p=>(A p).chart) at fA
    obtain ⟨p,rfl⟩:=eA
    obtain ⟨q,rfl⟩:=fA
    have D:ContDiffOn ℝ ∞ ((A p).chart.symm.trans (A q).chart) ((A p).chart.symm.trans (A q).chart).source:=
      fun y hy=>((A p).transition_is_smooth_at_every_point_of_its_entire_true_overlap (A q) y hy).contDiffWithinAt
    simpa [CutModel] using D
  let _ : IsManifold CutModel ∞ G:=smooth
  have inclusion:ContMDiff CutModel STModel ∞ (fun v:G=>v.val.val):=by
    intro x
    let a:=A x
    let e:=a.chart
    have ex:x∈e.source:=a.center
    have y:=a.writeSmooth (e x) (e.map_source ex)
    have ecol:ContMDiffAt CutModel CutModel ∞ e x:=by
      change ContMDiffAt CutModel CutModel ∞ (chartAt SpaceModel x) x
      exact (contMDiffOn_chart (I:=CutModel) (x:=x)).contMDiffAt (e.open_source.mem_nhds ex)
    apply (y.2.2.1.comp x ecol).congr_of_eventuallyEq
    filter_upwards [e.open_source.eventually_mem ex] with z hz
    have r:=a.writeSmooth (e z) (e.map_source hz)
    exact ((congrArg (fun u:G=>u.val.val) (e.left_inv hz)).symm).trans r.1
  let N := H.actualOutsideOpen
  let inc : G → N := fun v => v.val
  let π : N → OrbitSpace H.flow H.outside := H.actualOrbitProjection
  have doc : ContMDiff CutModel STModel ∞ inc :=
    (ContMDiff.subtypeVal_comp_iff N inc).mp inclusion
  have smoothπ : ContMDiff STModel CutModel ∞ π := H.actualOrbitProjection_smooth
  exact ⟨smooth, inclusion, smoothπ.comp doc⟩
end
end EMClassification
#print axioms EMClassification.actualSection_the_intrinsic_subspace_is_a_real_smooth_three_manifold_and_its_physical_inclusion_and_stationary_projection_are_both_smooth
