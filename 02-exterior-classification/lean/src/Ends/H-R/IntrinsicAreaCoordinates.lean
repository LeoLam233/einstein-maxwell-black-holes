import C30RSeatEndsProductAngleArea
import C30RSeatEndsOnePhysicalAngularMotion
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification
noncomputable section
/-- Coordinate the actual material-angle charts on the measure-theoretic
label plane by a single fixed linear isomorphism. In particular no charts
on an already assumed standard sphere enter the area/counting proof. -/
theorem a_native_two_dimensional_angle_manifold_on_the_real_marked_component_comes_with_a_genuine_open_smooth_label_plane_cover
    (X:Type*)[TopologicalSpace X][ChartedSpace (ℝ×ℝ) X][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ X]:
    let I:=𝓘(ℝ,ℝ×ℝ);let K:=𝓘(ℝ,LabelPlane)
    ∃e:X→OpenPartialHomeomorph X LabelPlane,(∀x,x∈(e x).source) ∧
     (∀i,ContMDiffOn I K ∞ (e i) (e i).source) ∧
     ∀i,ContMDiffOn K I ∞ (e i).symm (e i).target:=by
  intro I K
  let F:(ℝ×ℝ)≃L[ℝ]LabelPlane:=ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_prod,Module.finrank_self]
    simp [LabelPlane])
  let h:=F.toHomeomorph.toOpenPartialHomeomorph
  let e:=fun i:X=>(chartAt (ℝ×ℝ) i).trans h
  have sm:ContMDiff I K ∞ F:=contMDiff_iff_contDiff.mpr F.contDiff
  have re:ContMDiff K I ∞ F.symm:=contMDiff_iff_contDiff.mpr F.symm.contDiff
  refine ⟨e,fun i=>⟨mem_chart_source (ℝ×ℝ) i,mem_univ _⟩,?_,?_⟩
  · intro i y hy
    have src:y∈(chartAt (ℝ×ℝ) i).source:=hy.1
    have ch:ContMDiffAt I I ∞ (chartAt (ℝ×ℝ) i) y:=(contMDiffOn_chart (I:=I) (x:=i)).contMDiffAt ((chartAt (ℝ×ℝ) i).open_source.mem_nhds src)
    exact (sm.contMDiffAt.comp y ch).contMDiffWithinAt
  · intro i y hy
    have tgt:F.symm y∈(chartAt (ℝ×ℝ) i).target:=hy.2
    have ch:ContMDiffAt I I ∞ (chartAt (ℝ×ℝ) i).symm (F.symm y):=(contMDiffOn_chart_symm (I:=I) (x:=i)).contMDiffAt ((chartAt (ℝ×ℝ) i).open_target.mem_nhds tgt)
    exact (ch.comp y re.contMDiffAt).contMDiffWithinAt
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_native_two_dimensional_angle_manifold_on_the_real_marked_component_comes_with_a_genuine_open_smooth_label_plane_cover
