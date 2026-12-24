import integration_tod3.RestActualSpatialDivergencePairing
import integration_tod3.RestActualPhysicalGraphNativeMetricPositive
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 SpinClifford RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
variable {Q:Type*} [TopologicalSpace Q] [ChartedSpace SpaceModel Q]

theorem kn_actual_true_marked_gauss_scalars_smooth_in_each_own_chart_center_are_generically_smooth_on_the_whole_of_every_physical_chart_target_using_actual_two_way_smooth_overlap_coordinates
    (C:ActualSpatialMetricAtlas Q) (ec:∀p,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart p) (C.chart p).source)
    (ei:∀p,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart p).symm (C.chart p).target)
    (F:Q→ℝ) (center:∀q,ContDiffAt ℝ ∞ (F∘(C.chart q).symm) (C.chart q q)):
    restActualSpatialWrittenSmooth C F:=by
  intro p y hy
  let a:=C.chart p
  let q:=a.symm y
  let b:=C.chart q
  let u:=b∘a.symm
  have mem:q∈b.source:=C.memSource q
  have ac:ContMDiffAt NativeSpaceModel CutModel ∞ a.symm y:=(ei p y hy).contMDiffAt (a.open_target.mem_nhds hy)
  have bc:ContMDiffAt CutModel NativeSpaceModel ∞ b q:=(ec q q mem).contMDiffAt (b.open_source.mem_nhds mem)
  have tr:ContDiffAt ℝ ∞ u y:=contMDiffAt_iff_contDiffAt.mp (bc.comp y ac)
  have uf:u y=b q:=rfl
  have co:ContDiffAt ℝ ∞ (F∘b.symm) (u y):=uf.symm ▸ center q
  have nb:∀ᶠ z in 𝓝 y,a.symm z∈b.source:=ac.continuousAt (b.open_source.mem_nhds mem)
  have eq:(F∘a.symm)=ᶠ[𝓝 y](F∘b.symm)∘u:=nb.mono fun z hz=>by
    change F (a.symm z)=F (b.symm (b (a.symm z)))
    rw [b.left_inv hz]
  exact ((co.comp y tr).congr_of_eventuallyEq eq).contDiffWithinAt
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_true_marked_gauss_scalars_smooth_in_each_own_chart_center_are_generically_smooth_on_the_whole_of_every_physical_chart_target_using_actual_two_way_smooth_overlap_coordinates
