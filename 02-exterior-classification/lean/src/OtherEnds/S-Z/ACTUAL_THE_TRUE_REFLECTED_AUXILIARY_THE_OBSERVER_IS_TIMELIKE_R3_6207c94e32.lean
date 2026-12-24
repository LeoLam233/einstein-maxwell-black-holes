import TOD6_HORIZON_ACTUAL_LOCAL_OBSERVER_PHASE_METRIC_READ
import TOD6_HORIZON_ACTUAL_AUX_METRIC_REGULAR_AT_EDGE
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

theorem ClassificationInput.actual_smooth_null_generator_and_timelike_observer_have_a_positive_smooth_original_reflected_square_with_its_native_reading
    (H:ClassificationInput (M:=M) (S:=S)) (V X:(p:M)→TVec p) (W:Set M)
    (hV:∀ j z,z∈(extChartAt STModel j).target → ContDiffAt ℝ ∞ (writtenTime V j) z)
    (hXS:∀ q∈W,∀ j:M,q∈(extChartAt STModel j).source → ContDiffAt ℝ ∞ (writtenTime X j) (extChartAt STModel j q))
    (time:∀ q∈W,H.g q (V q) (V q)<0) (null:∀ q∈W,H.g q (X q) (X q)=0)
    (future:∀ q∈W,H.g q (X q) (H.timeDirection q)<0):
    let Q:=fun q:M=>horizon_auxiliary_observer_form (H.g q) (V q) (X q) (X q)
    (∀ q∈W,0<Q q) ∧ ContinuousOn Q W ∧ ∀ q∈W,∀ j:M,q∈(extChartAt STModel j).source →
      ContDiffAt ℝ ∞ (Q ∘ (extChartAt STModel j).symm) (extChartAt STModel j q):=by
  let Q:=fun q:M=>horizon_auxiliary_observer_form (H.g q) (V q) (X q) (X q)
  have read (j y:M) (hy:y∈(extChartAt STModel j).source):
      H.originalAuxiliaryNullMetric V j (extChartAt STModel j y)
        (writtenTime X j (extChartAt STModel j y)) (writtenTime X j (extChartAt STModel j y))=Q y:=by
    have same:writtenTime X j (extChartAt STModel j y)=chartForward j y (X y):=horizon_frame_written_generator_physical_read X j y hy
    rw [same]
    exact H.original_auxiliary_null_metric_read_pair V j y hy (X y) (X y)
  have hs (q:M) (hq:q∈W) (j:M) (hj:q∈(extChartAt STModel j).source):
      ContDiffAt ℝ ∞ (Q ∘ (extChartAt STModel j).symm) (extChartAt STModel j q):=by
    let d:=extChartAt STModel j
    let A:=H.originalAuxiliaryNullMetric V j
    let Y:=writtenTime X j
    have a:=H.original_auxiliary_metric_smooth_at_actual_observer_point V hV (time q hq) j hj
    have v:=hXS q hq j hj
    have h:ContDiffAt ℝ ∞ (fun z=>A z (Y z) (Y z)) (d q):=(a.clm_apply v).clm_apply v
    apply h.congr_of_eventuallyEq
    filter_upwards [(isOpen_extChartAt_target j).mem_nhds (d.map_source hj)] with z hz
    have hh:=read j (d.symm z) (d.map_target hz)
    change A (d (d.symm z)) (Y (d (d.symm z))) (Y (d (d.symm z)))=Q (d.symm z) at hh
    rw [d.right_inv hz] at hh
    exact hh.symm
  refine ⟨?_,?_,hs⟩
  · intro p hp
    have xx:X p≠0:=by
      intro h
      have z:=future p hp
      rw [h,map_zero,zero_apply] at z
      exact lt_irrefl _ z
    have nx:H.g p (V p) (X p)≠0:=by
      intro z
      have sym:=actualMetric_symmetry H.g H.lorentz p (X p) (V p)
      have hh:=actualLorentz_causalPerp_nonnegative H.g H.lorentz p (X p) (V p) xx (null p hp).le (sym.trans z)
      exact (not_le_of_gt (time p hp)) hh
    let B:ChartBilinear:=H.g p
    let v:SpaceTimeModel:=V p
    let x:SpaceTimeModel:=X p
    have hx:B x x=0:=null p hp
    change 0<horizon_auxiliary_observer_form B v x x
    rw [horizon_auxiliary_observer_form_apply B v x x,hx]
    change 0<0-2/H.g p (V p) (V p)*H.g p (V p) (X p)*H.g p (V p) (X p)
    have hneg:=mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg (by norm_num : 0<(2:ℝ)) (time p hp)) (sq_pos_of_ne_zero nx)
    nlinarith only [hneg]
  · intro p hp
    let d:=extChartAt STModel p
    have pp:p∈d.source:=mem_extChartAt_source p
    have hc:ContinuousAt d p:=(continuousOn_extChartAt p).continuousAt ((isOpen_extChartAt_source p).mem_nhds pp)
    have h:ContinuousAt (Q ∘ d.symm ∘ d) p:=((hs p hp p pp).continuousAt.comp hc)
    apply ContinuousAt.continuousWithinAt
    apply h.congr_of_eventuallyEq
    have event:∀ᶠ y in 𝓝 p,y∈d.source:=(isOpen_extChartAt_source p).mem_nhds pp
    exact event.mono fun y hy=>(congrArg Q (d.left_inv hy)).symm
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_smooth_null_generator_and_timelike_observer_have_a_positive_smooth_original_reflected_square_with_its_native_reading
