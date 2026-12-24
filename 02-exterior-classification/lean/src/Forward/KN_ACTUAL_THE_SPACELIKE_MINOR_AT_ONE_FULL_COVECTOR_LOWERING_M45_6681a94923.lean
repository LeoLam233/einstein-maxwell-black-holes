import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_ADM_METRIC_IS_THE_UNIT_DETERMINANT_SHEAR_OF_ITS_OWN_MEASURED_LAPSE_AND_SPATIAL_BLOCK_ON_EVERY_ROTATING_WINDOW_M40
import Mathlib.Topology.Instances.Matrix

/-! A section may be spacelike only where it is used. Open the
positive-minor room around the actual point rather than assuming
an unrelated full ambient foliation is spacelike. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd StationaryRicci ChartCovariance
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
local notation "E" => SpaceTimeModel

theorem kn_actual_a_single_original_positive_spatial_minor_gives_a_true_ambient_regular_lapse_and_fully_lowered_unit_normal_germ
    (G:Cov2) (Ω:Set E) (O:IsOpen Ω) (gs:∀i j,ContDiffOn ℝ ∞ (fun a=>G a i j) Ω)
    (lor:∀a∈Ω,(G a).det<0) (c:∀a∈Ω,MetricConnectionAt G a) (y:E) (hy:y∈Ω) (hd:0<(restMassPhysicalSpatialBlock G y).det):
    let n:=restMassTrueGraphNormal G
    let N:=restMassTrueGraphLapse G
    ContDiffAt ℝ ∞ n y ∧ ContDiffAt ℝ ∞ N y ∧ 0<n y 0 ∧ 0<N y ∧
      ∀ᶠ a in 𝓝 y,chartB G a (n a) (n a)= -1 ∧ ∀k:Ix4,chartB G a (n a) (eAxis k)=if k=0 then -N a else 0 := by
  intro n N
  let h:=restMassPhysicalSpatialBlock G
  have hc:ContinuousAt h y:=continuousAt_pi.mpr (fun i=>continuousAt_pi.mpr (fun j=>((gs i.succ j.succ).contDiffAt (O.mem_nhds hy)).continuousAt))
  have dc:ContinuousAt (fun a=>(h a).det) y:=
    (show Continuous (fun A:Matrix Ix3 Ix3 ℝ=>A.det) from continuous_id.matrix_det).continuousAt.comp hc
  have hp:∀ᶠ a in 𝓝 y,0<(h a).det:=dc.eventually (Ioi_mem_nhds hd)
  let V:Set E:=Ω∩{a|0<(h a).det}
  have hv:V∈𝓝 y:=inter_mem (O.mem_nhds hy) hp
  have sm:=rest_mass_true_graph_lapse_and_normal_smooth G V (fun i j=>(gs i j).mono (fun _ ha=>ha.1)) (fun a ha=>lor a ha.1) (fun _ ha=>ha.2)
  have norm (a:E) (ha:a∈V):=rest_mass_true_graph_normal_really_future_and_unit G a (c a ha.1) (lor a ha.1) ha.2
  have r:=norm y ⟨hy,hd⟩
  refine ⟨sm.2.contDiffAt hv,sm.1.contDiffAt hv,r.2.1,r.1,?_⟩
  filter_upwards [hv] with a ha
  exact ⟨(norm a ha).2.2.1,(norm a ha).2.2.2⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_a_single_original_positive_spatial_minor_gives_a_true_ambient_regular_lapse_and_fully_lowered_unit_normal_germ
