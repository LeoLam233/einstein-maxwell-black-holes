import TOD2_REALIZATION_KN_ACTUAL_SPHERE_COORDINATES_SMOOTH_R3
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! A map into the actual six-chart sphere is smooth when its
same three Cartesian components are smooth. This includes its poles. -/
namespace EMClassification.KNConverse
open Set Function Filter Topology
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
variable {E X:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X]
variable (I:ModelWithCorners ℝ E E)

theorem kn_actual_sphere_smooth_from_same_three_cartesian_rows
    (f:X→KNUnitDirection) (C:Continuous f)
    (D:∀i:Fin 3,ContMDiff I RModel ∞ (fun x=>(f x).val i)) :
    let _ : ChartedSpace (ℝ×ℝ) KNUnitDirection:=knOriginalUnitSphereChartedSpace
    ContMDiff I KNActualSphereModel ∞ f := by
  let _ : ChartedSpace (ℝ×ℝ) KNUnitDirection:=knOriginalUnitSphereChartedSpace
  let _ : IsManifold KNActualSphereModel ∞ KNUnitDirection:=knOriginalUnitSphereIsManifold
  change ContMDiff I KNActualSphereModel ∞ f
  intro x
  let y:=f x
  let e:=chartAt (ℝ×ℝ) y
  have Y : y∈e.source:=mem_chart_source _ _
  have T : e y∈e.target:=e.map_source Y
  have E₀ : ContMDiffAt KNActualSphereModel KNActualSphereModel ∞ e.symm (e y):=
    (contMDiffOn_chart_symm (I:=KNActualSphereModel) (x:=y)).contMDiffAt (e.open_target.mem_nhds T)
  have a : e∈atlas (ℝ×ℝ) KNUnitDirection:=chart_mem_atlas _ _
  change e∈range (fun p:Fin 3×Bool=>knActualSphereHemisphereChart p.1 p.2) at a
  obtain ⟨⟨i,b⟩,A⟩:=a
  let Q:=knActualCyclicPoleMove i
  have B : (e∘f)=fun x=>((f x).val (Q 0),(if b then (1:ℝ) else -1)*(f x).val (Q 1)) := by
    rw [←A]
    rfl
  have F₀ : ContMDiffAt I KNActualSphereModel ∞ (e∘f) x:=by
    rw [B]
    have C₀ := contMDiffAt_iff.mp ((D (Q 0)) x)
    have C₁ := contMDiffAt_iff.mp ((D (Q 1)) x)
    refine contMDiffAt_iff.mpr ⟨C₀.1.prodMk (continuousAt_const.mul C₁.1),?_⟩
    let s:=extChartAt I x
    have U : ContDiffWithinAt ℝ ∞ (fun z=>(f (s.symm z)).val (Q 0)) (range I) (s x):=C₀.2
    have V : ContDiffWithinAt ℝ ∞ (fun z=>(f (s.symm z)).val (Q 1)) (range I) (s x):=C₁.2
    exact U.prodMk (contDiffWithinAt_const.mul V)
  refine (E₀.comp x F₀).congr_of_eventuallyEq ?_
  filter_upwards [C.continuousAt.eventually (e.open_source.mem_nhds Y)] with z Z
  exact (e.left_inv Z).symm

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_sphere_smooth_from_same_three_cartesian_rows
