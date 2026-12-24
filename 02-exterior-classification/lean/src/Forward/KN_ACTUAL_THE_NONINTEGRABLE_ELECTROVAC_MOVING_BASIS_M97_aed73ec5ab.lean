import integration_tod3.RestActualMetricProducedFoliationNormal
import integration_tod3.RestActualFoliationNormalAcceleration
import TOD4_HORIZONTAL_AMBIENT_KOSZUL_R2
namespace EMClassification.Tod3.Recovery
open Tod4 RestHarmonic Set Filter
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
local notation "E" => SpaceTimeModel

def knActualMovingHorizontalVector (f:Ix4→E→E) (z v:E):E:=∑i:Ix4,v i • f i z

theorem kn_actual_a_stationary_moving_frame_preserving_the_true_canonical_metric_components_preserves_the_whole_actual_ambient_bilinear_pairing (G A:Cov2) (f:Ix4→E→E) (z:E)
    (met:∀i j,chartB A z (f i z) (f j z)=G z i j) (u v:E):
    chartB A z (knActualMovingHorizontalVector f z u) (knActualMovingHorizontalVector f z v)=chartB G z u v:=by
  unfold knActualMovingHorizontalVector
  conv_rhs =>
    rw [←sum_smul_eAxis u,←sum_smul_eAxis v]
  simp only [map_sum,_root_.sum_apply,map_smul,_root_.smul_apply,smul_eq_mul,met,chartB_axes]

theorem kn_actual_the_electrovac_moving_horizontal_frame_has_a_genuine_smooth_unit_normal_and_reads_the_original_positive_lapse_everywhere_with_no_new_normal_or_lapse_field_supplied
    (Ω:Set E) (G A:Cov2) (f:Ix4→E→E)
    (ds:∀i,ContDiffOn ℝ ∞ (f i) Ω) (gs:∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) Ω)
    (gc:∀z∈Ω,MetricConnectionAt G z) (lor:∀z∈Ω,(G z).det<0)
    (pos:∀z∈Ω,0<(restMassPhysicalSpatialBlock G z).det)
    (met:∀z∈Ω,∀i j,chartB A z (f i z) (f j z)=G z i j):
    let n:=fun z=>knActualMovingHorizontalVector f z (restMassTrueGraphNormal G z)
    ContDiffOn ℝ ∞ n Ω ∧ ∀z∈Ω,
      0<restMassTrueGraphLapse G z ∧ chartB A z (n z) (n z)= -1 ∧
      chartB A z (n z) (f 0 z)= -restMassTrueGraphLapse G z ∧
      ∀i:Ix3,chartB A z (n z) (f i.succ z)=0:=by
  intro n
  have sm:=(rest_mass_true_graph_lapse_and_normal_smooth G Ω gs lor pos).2
  have ns:ContDiffOn ℝ ∞ n Ω:=by
    apply ContDiffOn.sum
    intro i _
    let π:E→L[ℝ]ℝ:=PiLp.proj 2 (fun _:Ix4=>ℝ) i
    exact (π.contDiff.comp_contDiffOn sm).smul (ds i)
  refine ⟨ns,?_⟩
  intro z hz
  have base:=rest_mass_true_graph_normal_really_future_and_unit G z (gc z hz) (lor z hz) (pos z hz)
  have GR:=kn_actual_a_stationary_moving_frame_preserving_the_true_canonical_metric_components_preserves_the_whole_actual_ambient_bilinear_pairing G A f z (met z hz)
  have ax(i:Ix4):knActualMovingHorizontalVector f z (eAxis i)=f i z:=by
    simp [knActualMovingHorizontalVector,eAxis,ite_smul]
  have cov(i:Ix4):chartB A z (n z) (f i z)=if i=0 then -restMassTrueGraphLapse G z else 0:=by
    rw [←ax,GR]
    exact base.2.2.2 i
  refine ⟨base.1,(GR _ _).trans base.2.2.1,?_,?_⟩
  · simpa using cov 0
  · intro i
    simpa using cov i.succ

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_electrovac_moving_horizontal_frame_has_a_genuine_smooth_unit_normal_and_reads_the_original_positive_lapse_everywhere_with_no_new_normal_or_lapse_field_supplied
