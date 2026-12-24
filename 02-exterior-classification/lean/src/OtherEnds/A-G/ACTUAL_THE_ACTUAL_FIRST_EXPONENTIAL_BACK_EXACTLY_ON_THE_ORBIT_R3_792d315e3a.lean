import TOD6_OTHER_END_ACTUAL_EVERY_ORIGINAL_CHART_RECONSTRUCTION_OF_THE_WRITTEN_MARKED_FRAME_RETURNS_THE_VERY_SAME_PHYSICAL_DOUBLE_EXPONENTIAL_AT_ALL_LAUNCHES_AND_TRANSVERSE_HEIGHTS_R3
import TOD6_OTHER_END_ACTUAL_THE_GENUINE_FIRST_EXPONENTIAL_AND_ITS_OWN_PARALLEL_NULL_INITIAL_VELOCITY_HAVE_A_JOINTLY_SMOOTH_ORIGINAL_CHART_READING_TO_EVERY_ORDER_AT_ONCE
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

def ClassificationInput.originalChartFirstRadialPairFromMarkedState (H:ClassificationInput (M:=M) (S:=S))
    (j:M) (v:(ℝ×ℝ)×OriginalMarkedFrameState) : SpaceTimeModel×SpaceTimeModel :=
  let e:=extChartAt STModel j
  let q:=v.2
  let a:=e.symm q.1.1
  let D:=originalMarkedScreenWrite j q
  let k:=chartBackward j a q.1.2
  let B:=H.actualExpBase (a,D v.1)
  let K:=(H.generatorActualTransportEnd ((a,D v.1),k)).2
  (e B,chartForward j B K)

/-- One open parameter space supplies both charts for the real first-flight
endpoint and transported null. There is no transverse derivative on labels. -/
theorem ClassificationInput.other_end_actual_first_radial_pair_is_smooth_in_the_entire_open_written_marked_state_at_each_rest_input
    (H:ClassificationInput (M:=M) (S:=S)) (j:M) (x:OriginalMarkedFrameState)
    (hx:x.1.1∈(extChartAt STModel j).target):
    ContDiffAt ℝ ∞ (H.originalChartFirstRadialPairFromMarkedState j) ((0:ℝ×ℝ),x):=by
  let e:=extChartAt STModel j
  let b:=fun q:OriginalMarkedFrameState => e.symm q.1.1
  let D:=originalMarkedScreenWrite j
  let k:=fun q:OriginalMarkedFrameState => chartBackward j (b q) q.1.2
  have he:ContinuousAt (fun q:OriginalMarkedFrameState => q.1.1) x:=continuous_fst.fst.continuousAt
  have hh:∀ᶠ q:OriginalMarkedFrameState in 𝓝 x,q.1.1∈e.target:=he.preimage_mem_nhds ((isOpen_extChartAt_target j).mem_nhds hx)
  have hs:b x∈e.source:=e.map_target hx
  have hb:ContinuousAt b x:=((continuousOn_extChartAt_symm j).continuousAt ((isOpen_extChartAt_target j).mem_nhds hx)).comp (f:=fun q:OriginalMarkedFrameState => q.1.1) he
  have hB:ContDiffAt ℝ ∞ (fun q:OriginalMarkedFrameState => e (b q)) x:=by
    apply (contDiffAt_fst.fst : ContDiffAt ℝ ∞ (fun q:OriginalMarkedFrameState => q.1.1) x).congr_of_eventuallyEq
    exact hh.mono (fun q hq => e.right_inv hq)
  have hk:ContDiffAt ℝ ∞ (fun q:OriginalMarkedFrameState => chartForward j (b q) (k q)) x:=by
    apply (contDiffAt_fst.snd : ContDiffAt ℝ ∞ (fun q:OriginalMarkedFrameState => q.1.2) x).congr_of_eventuallyEq
    exact hh.mono (fun q hq => chartForward_backward j (b q) (e.map_target hq) q.1.2)
  have hD:ContDiffAt ℝ ∞ (fun q:OriginalMarkedFrameState => (chartForward j (b q)).comp (D q)) x:=by
    let f:=ContinuousLinearMap.fst ℝ ℝ ℝ
    let g:=ContinuousLinearMap.snd ℝ ℝ ℝ
    let U:=ContinuousLinearMap.smulRightL ℝ (ℝ×ℝ) SpaceTimeModel
    have h₁:ContDiffAt ℝ ∞ (fun q:OriginalMarkedFrameState => (U f) q.2.1) x:=(U f).contDiff.contDiffAt.comp (f:=fun q:OriginalMarkedFrameState => q.2.1) x contDiffAt_snd.fst
    have h₂:ContDiffAt ℝ ∞ (fun q:OriginalMarkedFrameState => (U g) q.2.2) x:=(U g).contDiff.contDiffAt.comp (f:=fun q:OriginalMarkedFrameState => q.2.2) x contDiffAt_snd.snd
    apply (h₁.add h₂).congr_of_eventuallyEq
    filter_upwards [hh] with q hq
    apply ContinuousLinearMap.ext
    intro w
    exact chartForward_backward j (b q) (e.map_target hq) (originalMarkedScreenRead q.2.1 q.2.2 w)
  let z:((ℝ×ℝ)×OriginalMarkedFrameState):=(0,x)
  let b':=fun y:(ℝ×ℝ)×OriginalMarkedFrameState => b y.2
  let u':=fun y:(ℝ×ℝ)×OriginalMarkedFrameState => D y.2 y.1
  let k':=fun y:(ℝ×ℝ)×OriginalMarkedFrameState => k y.2
  have hU:ContDiffAt ℝ ∞ (fun y:(ℝ×ℝ)×OriginalMarkedFrameState => chartForward j (b' y) (u' y)) z:=
    (hD.comp (f:=Prod.snd) z contDiffAt_snd).clm_apply contDiffAt_fst
  have h0:u' z=0:=(D x).map_zero
  exact (H.other_end_actual_moving_physical_base_and_radially_parallel_generator_have_an_infinite_order_native_chart_germ
    b' u' k' z j hs (ContinuousAt.comp (g:=b) (f:=Prod.snd) hb (continuous_snd.continuousAt (x:=z))) h0
    (hB.comp (f:=Prod.snd) z contDiffAt_snd) hU (hk.comp (f:=Prod.snd) z contDiffAt_snd)).2

theorem ClassificationInput.other_end_actual_reconstructing_both_first_radial_slots_from_a_mark_returns_the_same_physical_base_and_parallel_null_for_every_displacement
    (H:ClassificationInput (M:=M) (S:=S)) (j:M) (γ:ℝ→M) (L:(q:M)→TVec q) (E:Fin 2→ℝ→SpaceTimeModel)
    (t:ℝ) (hs:γ t∈(extChartAt STModel j).source) (w:ℝ×ℝ) :
    let e:=extChartAt STModel j
    let B:=H.originalMarkedOrbitDisk γ E w t
    let K:=H.originalMarkedOrbitRadial γ L E (w,t)
    H.originalChartFirstRadialPairFromMarkedState j (w,writtenOriginalMarkedFrame γ L E j t)=(e B,chartForward j B K):=by
  let q:=writtenOriginalMarkedFrame γ L E j t
  let e:=extChartAt STModel j
  have hb:e.symm q.1.1=γ t:=e.left_inv hs
  have hK:chartBackward j (e.symm q.1.1) q.1.2=L (γ t):=by
    rw [hb]
    exact chartBackward_forward j (γ t) hs _
  have hD:originalMarkedScreenWrite j q=genuineScreenDiskLaunch (E 0 t) (E 1 t):=by
    apply ContinuousLinearMap.ext
    intro b
    change chartBackward j (e.symm q.1.1) (b.1 • chartForward j (γ t) (E 0 t)+b.2 • chartForward j (γ t) (E 1 t))=b.1 • E 0 t+b.2 • E 1 t
    rw [hb,(chartBackward j (γ t)).map_add,(chartBackward j (γ t)).map_smul,(chartBackward j (γ t)).map_smul]
    exact congrArg₂ (·+·) (congrArg (fun v:SpaceTimeModel => b.1 • v) (chartBackward_forward j (γ t) hs (E 0 t))) (congrArg (fun v:SpaceTimeModel => b.2 • v) (chartBackward_forward j (γ t) hs (E 1 t)))
  let Build:=fun (a:M) (D:(ℝ×ℝ)→L[ℝ]SpaceTimeModel) (l:SpaceTimeModel) =>
    let B:=H.actualExpBase (a,D w)
    let K:=(H.generatorActualTransportEnd ((a,D w),l)).2
    (e B,chartForward j B K)
  exact (congrArg (fun a:M => Build a (originalMarkedScreenWrite j q) (chartBackward j (e.symm q.1.1) q.1.2)) hb).trans
    (congrArg₂ (Build (γ t)) hD hK)
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_first_radial_pair_is_smooth_in_the_entire_open_written_marked_state_at_each_rest_input
#print axioms EMClassification.ClassificationInput.other_end_actual_reconstructing_both_first_radial_slots_from_a_mark_returns_the_same_physical_base_and_parallel_null_for_every_displacement
