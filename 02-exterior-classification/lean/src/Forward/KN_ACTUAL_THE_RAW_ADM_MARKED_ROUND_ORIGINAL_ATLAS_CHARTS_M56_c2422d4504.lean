import TOD2_FORWARD_KN_ACTUAL_THE_UNSCALED_ADM_MASS_PRODUCES_THE_CORRECT_RADIUS_AND_CENTER_OF_THE_TRUE_LOCAL_CONE_WITHOUT_CHANGING_THE_SPACETIME_OR_FIELD_M55
import TOD2_FORWARD_KN_ACTUAL_ONE_GLOBAL_CENTER_AND_RADIUS_FOR_THE_ROUND_ORBIT_FROM_THE_SAME_PARALLEL_ELECTRIC_GRADIENT_M30

namespace EMClassification.Tod3.Recovery
open Set Filter Function Metric SpinClifford PairedGeometry
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4900000
variable {B:Type*} [TopologicalSpace B] [PreconnectedSpace B]

def knActualRawMassAtlasConeCenter (A:ActualSpatialMetricAtlas B) (l:B→ℝ) (Y:B→SpaceModel) (μ:ℝ) (q x:B):SpaceModel:=
  actualRecoveryConeCenterVector (Y∘(A.chart q).symm)
    (fun z=>μ^2 • actualRecoveryLogVector (A.metric q) (l∘(A.chart q).symm) z) (A.chart q x)

omit [PreconnectedSpace B] in
theorem kn_actual_dimensionful_center_is_an_affine_expression_in_the_genuine_chart_center
    (A:ActualSpatialMetricAtlas B) (l:B→ℝ) (Y:B→SpaceModel) (μ:ℝ) (q x:B) (hx:x∈(A.chart q).source):
    knActualRawMassAtlasConeCenter A l Y μ q x=Y x-μ^2 • (Y x-knActualAtlasPhysicalConeCenter A l Y q x):=by
  let X:=WithLp.toLp 2 (actualRecoveryLogVector (A.metric q) (l∘(A.chart q).symm) ((A.chart q) x))
  let L:=fderiv ℝ (Y∘(A.chart q).symm) ((A.chart q) x)
  change Y ((A.chart q).symm ((A.chart q) x))-L (μ^2 • X)=Y x-μ^2 • (Y x-(Y ((A.chart q).symm ((A.chart q) x))-L X))
  rw [(A.chart q).left_inv hx,map_smul,sub_sub_cancel]

theorem kn_actual_the_one_dimensional_ADM_mass_in_the_unscaled_original_Atlas_fixes_the_same_global_developing_center_and_the_radius_mu_times_l
    (A:ActualSpatialMetricAtlas B) (l:B→ℝ) (Y:B→SpaceModel) (b:B) (μ:ℝ) (mp:0<μ)
    (lp:∀x,0<l x)
    (ls:∀q,ContDiffOn ℝ 2 (l∘(A.chart q).symm) (A.chart q).target)
    (ys:∀q,ContDiffOn ℝ 2 (Y∘(A.chart q).symm) (A.chart q).target)
    (sy:∀q z,z∈(A.chart q).target→∀i j,A.metric q z i j=A.metric q z j i)
    (hp:∀q z,z∈(A.chart q).target→∀w:Tangent,w≠0→0<spinPhysicalQuadratic (A.metric q z) w)
    (unit:∀q z,z∈(A.chart q).target→∑ j:Ix3,
      nativeSpinConformalLogDifferential (l∘(A.chart q).symm) z j*
        actualRecoveryLogVector (A.metric q) (l∘(A.chart q).symm) z j=μ⁻¹^2)
    (par:∀q z,z∈(A.chart q).target→∀i k,actualRecoveryWrittenCovariant (A.metric q)
      (actualRecoveryLogVector (A.metric q) (l∘(A.chart q).symm)) z i k=0)
    (gram:∀q z,z∈(A.chart q).target→let J:=actualNativeSpatialJacobian (Y∘(A.chart q).symm) z
      J.transpose*J=nativeSpinConformalMetric (A.metric q) (l∘(A.chart q).symm) z) :
    ∃c:SpaceModel,(∀q x,x∈(A.chart q).source→knActualRawMassAtlasConeCenter A l Y μ q x=c) ∧
      ∀x,dist (Y x) c=μ*l x := by
  let C:B→SpaceModel:=fun q=>knActualRawMassAtlasConeCenter A l Y μ q q
  have agree (q x:B) (hx:x∈(A.chart q).source):C x=knActualRawMassAtlasConeCenter A l Y μ q x:=by
    let U:=A.chart q
    have iz:=U.open_target.mem_nhds (U.map_source hx)
    have eq:=kn_actual_log_gradient_developed_center_computed_in_any_two_genuine_orbit_charts_is_identical A l Y x q x
      (A.memSource x) hx ((ls q).contDiffAt iz |>.differentiableAt (by norm_num)) ((ys q).contDiffAt iz |>.differentiableAt (by norm_num))
    change knActualRawMassAtlasConeCenter A l Y μ x x=knActualRawMassAtlasConeCenter A l Y μ q x
    rw [kn_actual_dimensionful_center_is_an_affine_expression_in_the_genuine_chart_center A l Y μ x x (A.memSource x),kn_actual_dimensionful_center_is_an_affine_expression_in_the_genuine_chart_center A l Y μ q x hx,eq]
  have room (q:B):∃V:Set B,IsOpen V ∧ q∈V ∧ ∀x∈V,C x=C q ∧ dist (Y x) (C q)=μ*l x:=by
    let e:=A.chart q
    let z:=e q
    have qin:q∈e.source:=A.memSource q
    obtain ⟨r,r0,inr⟩:=Metric.isOpen_iff.mp e.open_target z (e.map_source qin)
    let O:=Metric.ball z r
    have iz:z∈O:=Metric.mem_ball_self r0
    let V:=e.source∩e ⁻¹' O
    have Vo:IsOpen V:=e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
    have computed:=kn_actual_the_same_unscaled_native_development_has_mass_times_the_physical_lapse_radius_in_every_connected_original_room
      O Metric.isOpen_ball (convex_ball z r).isPreconnected z iz (A.metric q) (l∘e.symm) (Y∘e.symm)
      (fun y _=>lp (e.symm y)) ((ls q).mono inr) ((ys q).mono inr)
      (fun i j=>(A.metricSmooth q i j).mono inr) (fun y hy=>sy q y (inr hy)) (fun y hy=>hp q y (inr hy))
      μ mp (fun y hy=>unit q y (inr hy)) (fun y hy=>par q y (inr hy)) (fun y hy=>gram q y (inr hy))
    refine ⟨V,Vo,⟨qin,iz⟩,?_⟩
    intro x hx
    obtain ⟨cx,rad⟩:=computed (e x) hx.2
    change knActualRawMassAtlasConeCenter A l Y μ q x=C q at cx
    change dist (Y (e.symm (e x))) (C q)=μ*l (e.symm (e x)) at rad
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
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_one_dimensional_ADM_mass_in_the_unscaled_original_Atlas_fixes_the_same_global_developing_center_and_the_radius_mu_times_l
