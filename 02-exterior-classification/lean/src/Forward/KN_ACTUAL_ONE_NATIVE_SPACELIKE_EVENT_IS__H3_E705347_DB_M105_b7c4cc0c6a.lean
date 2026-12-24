import TOD2_FORWARD_KN_ACTUAL_THE_NONINTEGRABLE_HORIZONTAL_FRAME_HAS_ITS_OWN_EVERYWHERE_SMOOTH_TIMELIKE_UNIT_NORMAL_COMPUTED_FROM_THE_PHYSICAL_GRAPH_GRAM_AND_THE_SAME_ELECTROVAC_MOVING_BASIS_M97
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 RestHarmonic SpinClifford StationaryRicci StationaryTransform ChartCovariance
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1280000
local notation "E" => SpaceTimeModel

theorem kn_actual_a_single_spacelike_spatial_block_of_the_given_electrovac_moving_frame_produces_an_open_smooth_normal_and_positive_lapse_window_for_that_same_specified_primitive
    (Ω:Set E) (o:IsOpen Ω) (G A:Cov2) (e:Ix4→E→E) (Q:E→FourMatrix) (x:E) (hx:x∈Ω)
    (gs:∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) Ω)
    (cc:∀z∈Ω,MetricConnectionAt G z) (lor:∀z∈Ω,(G z).det<0)
    (pos:0<(restMassPhysicalSpatialBlock G x).det)
    (all:∀z∈Ω,e 0 z=eAxis 0 ∧ (∀i,ContDiffAt ℝ ∞ (e i) z) ∧
        (∀i j,chartB A z (e i z) (e j z)=G z i j) ∧
        (∀i,chartTrueFieldBracket (fun _=>eAxis 0) (e i) z=0) ∧
        (∀i j,chartTrueFieldBracket (e i) (e j) z=Q z i j • eAxis 0)):
    let n:=fun z=>knActualMovingHorizontalVector e z (restMassTrueGraphNormal G z)
    ∃R:Set E,IsOpen R ∧ x∈R ∧ R⊆Ω ∧ (∀i,ContDiffOn ℝ ∞ (e i) R) ∧ ContDiffOn ℝ ∞ n R ∧ ∀z∈R,
        e 0 z=eAxis 0 ∧ (∀i j,chartB A z (e i z) (e j z)=G z i j) ∧
        (∀i,chartTrueFieldBracket (fun _=>eAxis 0) (e i) z=0) ∧
        (∀i j,chartTrueFieldBracket (e i) (e j) z=Q z i j • eAxis 0) ∧
        0<restMassTrueGraphLapse G z ∧ chartB A z (n z) (n z)= -1 ∧
        chartB A z (n z) (eAxis 0)= -restMassTrueGraphLapse G z ∧
        ∀i:Ix3,chartB A z (n z) (e i.succ z)=0:=by
  intro n
  have continuousBlock:ContinuousOn (restMassPhysicalSpatialBlock G) Ω:=by
    intro z hz
    exact (continuousAt_pi.mpr (fun i:Ix3=>continuousAt_pi.mpr (fun j:Ix3=>((gs i.succ j.succ).contDiffAt (o.mem_nhds hz)).continuousAt))).continuousWithinAt
  let R:=Ω∩(fun z=>(restMassPhysicalSpatialBlock G z).det) ⁻¹' Ioi 0
  have op:IsOpen R:=(((@continuous_id SpinRealMatrix _).matrix_det).continuousOn.comp continuousBlock (fun _ _=>mem_univ _)).isOpen_inter_preimage o isOpen_Ioi
  have fe(i:Ix4):ContDiffOn ℝ ∞ (e i) R:=fun z hz=>((all z hz.1).2.1 i).contDiffWithinAt
  have norm:=kn_actual_the_electrovac_moving_horizontal_frame_has_a_genuine_smooth_unit_normal_and_reads_the_original_positive_lapse_everywhere_with_no_new_normal_or_lapse_field_supplied R G A e fe
    (fun i j=>(gs i j).mono inter_subset_left) (fun z hz=>cc z hz.1) (fun z hz=>lor z hz.1) (fun _ hz=>hz.2) (fun z hz=>(all z hz.1).2.2.1)
  refine ⟨R,op,⟨hx,pos⟩,inter_subset_left,fe,norm.1,?_⟩
  intro z hz
  obtain ⟨time,_,gram,comm,br⟩:=all z hz.1
  obtain ⟨np,unit,tag,perp⟩:=norm.2 z hz
  refine ⟨time,gram,comm,br,np,unit,?_,perp⟩
  exact (congrArg (fun v=>chartB A z (n z) v) time).symm.trans tag
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_a_single_spacelike_spatial_block_of_the_given_electrovac_moving_frame_produces_an_open_smooth_normal_and_positive_lapse_window_for_that_same_specified_primitive
