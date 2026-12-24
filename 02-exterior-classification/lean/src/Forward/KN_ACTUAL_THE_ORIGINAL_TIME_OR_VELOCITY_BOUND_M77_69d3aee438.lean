import TOD4_S1_ACTUAL_TRUE_CONORMAL_STRICT_ON_NEARBY_FUTURE_CONES_R3
import STATIONARY_WRITTEN_CHART_CORE_R3
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_single_original_time_orientation_applied_to_the_differential_of_a_C_one_scalar_is_continuous_on_its_entire_original_open_domain
    (H:ClassificationInput (M:=M) (S:=S)) (O:Set M) (op:IsOpen O) (P:M→ℝ) (reg:ContMDiffOn STModel RModel 1 P O):
    ContinuousOn (fun z=>mfderiv STModel RModel P z (H.timeDirection z)) O:=by
  intro x hx
  let e:=extChartAt STModel x
  let y:=e x
  have xs:x∈e.source:=mem_extChartAt_source x
  have yt:y∈e.target:=e.map_source xs
  have to':IsOpen e.target:=isOpen_extChartAt_target x
  let f:=P∘e.symm
  let V:=writtenTime H.timeDirection x
  have es:ContMDiffOn STModel STModel 1 e.symm e.target:=contMDiffOn_extChartAt_symm x
  have bydef(z:E) (hz:z∈e.target) (zo:e.symm z∈O):
      fderiv ℝ f z (V z)=mfderiv STModel RModel P (e.symm z) (H.timeDirection (e.symm z)):=by
    have ps:MDifferentiableAt STModel RModel P (e.symm z):=((reg.contMDiffAt (op.mem_nhds zo)).mdifferentiableAt (by norm_num))
    have ei:MDifferentiableAt STModel STModel e.symm z:=(es.contMDiffAt (to'.mem_nhds hz)).mdifferentiableAt (by norm_num)
    change fderiv ℝ (P∘e.symm) z (V z)=_
    have jf:mfderiv STModel RModel (P∘e.symm) z=fderiv ℝ (P∘e.symm) z:=mfderiv_eq_fderiv
    rw [←jf,mfderiv_comp z ps ei]
    change mfderiv STModel RModel P (e.symm z) (mfderiv STModel STModel e.symm z (V z))=_
    exact congrArg (mfderiv STModel RModel P (e.symm z)) (writtenTime_read H.timeDirection x z hz)
  have yx:e.symm y=x:=e.left_inv xs
  have Pc:ContMDiffAt STModel RModel 1 P (e.symm y):=yx.symm ▸ reg.contMDiffAt (op.mem_nhds hx)
  have fs:ContDiffAt ℝ 1 f y:=contMDiffAt_iff_contDiffAt.mp (Pc.comp y (es.contMDiffAt (to'.mem_nhds yt)))
  have vd:ContinuousAt V y:=(H.direction_continuous x).continuousAt (to'.mem_nhds yt)
  have cc:ContinuousAt (fun z:E=>fderiv ℝ f z (V z)) y:=(fs.continuousAt_fderiv (by norm_num)).clm_apply vd
  have ec:ContinuousAt e x:=(mdifferentiableAt_extChartAt (I:=STModel) (x:=x) (mem_chart_source _ _)).continuousAt
  have g:ContinuousAt (fun z:M=>fderiv ℝ f (e z) (V (e z))) x:=cc.comp ec
  have eq:(fun z:M=>mfderiv STModel RModel P z (H.timeDirection z))=ᶠ[𝓝 x](fun z=>fderiv ℝ f (e z) (V (e z))):=by
    filter_upwards [(isOpen_extChartAt_source (I:=STModel) x).eventually_mem xs,op.eventually_mem hx] with z hz zo
    have ez:e.symm (e z)=z:=e.left_inv hz
    have h:=bydef (e z) (e.map_source hz) (ez.symm ▸ zo)
    rw [ez] at h
    exact h.symm
  exact (g.congr_of_eventuallyEq eq).continuousWithinAt

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_single_original_time_orientation_applied_to_the_differential_of_a_C_one_scalar_is_continuous_on_its_entire_original_open_domain
