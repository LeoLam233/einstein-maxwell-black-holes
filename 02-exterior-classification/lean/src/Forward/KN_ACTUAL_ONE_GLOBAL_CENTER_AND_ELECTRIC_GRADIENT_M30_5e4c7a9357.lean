import TOD2_FORWARD_KN_ACTUAL_THE_PHYSICAL_LOG_LAPSE_GRADIENT_GENERATES_ONE_DEVELOPED_CONE_CENTER_AND_ITS_EXACT_RADIUS_M30
import TOD2_FORWARD_KN_ACTUAL_THE_GRADIENT_CENTER_VECTOR_GLUES_ACROSS_DIFFERENT_ORIGINAL_DEVELOPING_CHARTS_M28

/-! The geometric origin in the round developing space is a conclusion:
local Euler-vector centers from distinct actual orbit charts agree on
overlaps and become one constant on the original connected orbit. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Metric SpinClifford PairedGeometry
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
variable {B:Type*} [TopologicalSpace B] [PreconnectedSpace B]

theorem kn_actual_one_global_center_and_polar_radius_follow_from_the_actual_parallel_unit_gradient
    (A:ActualSpatialMetricAtlas B) (l:B→ℝ) (Y:B→SpaceModel) (b:B)
    (lp:∀x,0<l x)
    (ls:∀q,ContDiffOn ℝ 2 (l∘(A.chart q).symm) (A.chart q).target)
    (ys:∀q,ContDiffOn ℝ 2 (Y∘(A.chart q).symm) (A.chart q).target)
    (sy:∀q z,z∈(A.chart q).target→∀i j,A.metric q z i j=A.metric q z j i)
    (hp:∀q z,z∈(A.chart q).target→∀w:Tangent,w≠0→0<spinPhysicalQuadratic (A.metric q z) w)
    (unit:∀q z,z∈(A.chart q).target→∑ j:Ix3,
      nativeSpinConformalLogDifferential (l∘(A.chart q).symm) z j*
        actualRecoveryLogVector (A.metric q) (l∘(A.chart q).symm) z j=1)
    (par:∀q z,z∈(A.chart q).target→∀i k,actualRecoveryWrittenCovariant (A.metric q)
      (actualRecoveryLogVector (A.metric q) (l∘(A.chart q).symm)) z i k=0)
    (gram:∀q z,z∈(A.chart q).target→let J:=actualNativeSpatialJacobian (Y∘(A.chart q).symm) z
      J.transpose*J=nativeSpinConformalMetric (A.metric q) (l∘(A.chart q).symm) z) :
    ∃c:SpaceModel,(∀q x,x∈(A.chart q).source→knActualAtlasPhysicalConeCenter A l Y q x=c) ∧
      ∀x,dist (Y x) c=l x := by
  let C:B→SpaceModel:=fun q=>knActualAtlasPhysicalConeCenter A l Y q q
  have agree (q x:B) (hx:x∈(A.chart q).source):C x=knActualAtlasPhysicalConeCenter A l Y q x:=by
    let U:=A.chart q
    have iz:=U.open_target.mem_nhds (U.map_source hx)
    exact kn_actual_log_gradient_developed_center_computed_in_any_two_genuine_orbit_charts_is_identical A l Y x q x
      (A.memSource x) hx ((ls q).contDiffAt iz |>.differentiableAt (by norm_num)) ((ys q).contDiffAt iz |>.differentiableAt (by norm_num))
  have room (q:B):∃V:Set B,IsOpen V ∧ q∈V ∧ ∀x∈V,C x=C q ∧ dist (Y x) (C q)=l x:=by
    let e:=A.chart q
    let z:=e q
    have qin:q∈e.source:=A.memSource q
    obtain ⟨r,r0,inr⟩:=Metric.isOpen_iff.mp e.open_target z (e.map_source qin)
    let O:=Metric.ball z r
    have iz:z∈O:=Metric.mem_ball_self r0
    let V:=e.source∩e ⁻¹' O
    have Vo:IsOpen V:=e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
    have computed:=kn_actual_same_development_produces_its_physical_cone_center_and_lapse_radius_on_connected_native_rooms
      O Metric.isOpen_ball (convex_ball z r).isPreconnected z iz (A.metric q) (l∘e.symm) (Y∘e.symm)
      (fun y _=>lp (e.symm y)) ((ls q).mono inr) ((ys q).mono inr)
      (fun i j=>(A.metricSmooth q i j).mono inr) (fun y hy=>sy q y (inr hy)) (fun y hy=>hp q y (inr hy))
      (fun y hy=>unit q y (inr hy)) (fun y hy=>par q y (inr hy)) (fun y hy=>gram q y (inr hy))
    refine ⟨V,Vo,⟨qin,iz⟩,?_⟩
    intro x hx
    obtain ⟨cx,rad⟩:=computed (e x) hx.2
    change knActualAtlasPhysicalConeCenter A l Y q x=C q at cx
    change dist (Y (e.symm (e x))) (C q)=l (e.symm (e x)) at rad
    rw [e.left_inv hx.1] at rad
    exact ⟨(agree q x hx.1).trans cx,rad⟩
  have LC:IsLocallyConstant C:=by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    obtain ⟨V,vo,vx,all⟩:=room x
    exact (vo.eventually_mem vx).mono (fun z hz=>(all z hz).1)
  refine ⟨C b,fun q x hx=>(agree q x hx).symm.trans (LC.apply_eq_of_preconnectedSpace x b),?_⟩
  intro x
  obtain ⟨V,_,vx,all⟩:=room x
  rw [←LC.apply_eq_of_preconnectedSpace x b]
  exact (all x vx).2

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_one_global_center_and_polar_radius_follow_from_the_actual_parallel_unit_gradient
