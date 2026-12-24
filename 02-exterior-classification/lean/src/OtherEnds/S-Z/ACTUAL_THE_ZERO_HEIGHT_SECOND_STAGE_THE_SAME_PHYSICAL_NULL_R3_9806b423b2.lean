import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_FIRST_EXPONENTIAL_AND_ITS_OWN_TRANSPORTED_NULL_IN_ONE_FIXED_PHYSICAL_CHART_ARE_SMOOTH_FUNCTIONS_OF_THE_OPEN_AMBIENT_MARKED_DATA_AND_READ_BACK_EXACTLY_ON_THE_ORBIT_R3
import TOD6_HORIZON_ACTUAL_GENUINE_PHASE_LOCAL_CONTINUITY_R2
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

def ClassificationInput.originalChartTransversePhaseFromMarkedState (H:ClassificationInput (M:=M) (S:=S))
    (j:M) (W:(p:M)→TVec p) (v:(ℝ×ℝ)×OriginalMarkedFrameState) : OriginalHorizonPhase M :=
  let e:=extChartAt STModel j
  let q:=v.2
  let a:=e.symm q.1.1
  let D:=originalMarkedScreenWrite j q
  let k:=(H.generatorActualTransportEnd ((a,D v.1),chartBackward j a q.1.2)).2
  let F:=fun w:ℝ×ℝ => H.actualExpBase (a,D w)
  let X:=mfderiv 𝓘(ℝ,ℝ×ℝ) STModel F v.1
  let N:=H.originalHorizonPhysicalTransverse (F v.1) k (X (1,0)) (X (0,1)) (W (F v.1))
  ⟨(F v.1,N)⟩

theorem ClassificationInput.other_end_actual_the_native_transverse_phase_is_continuous_at_every_input_of_one_open_marked_room_about_the_true_rest_frame
    (H:ClassificationInput (M:=M) (S:=S)) (j:M) (x:OriginalMarkedFrameState)
    (W:(p:M)→TVec p) (hx:x.1.1∈(extChartAt STModel j).target)
    (hW:∀ v∈(extChartAt STModel j).target,ContDiffAt ℝ ∞ (writtenTime W j) v)
    (hPair:let b:=(extChartAt STModel j).symm x.1.1
      H.g b (chartBackward j b x.1.2) (W b)≠0)
    (hGram:let b:=(extChartAt STModel j).symm x.1.1
      horizonScreenGramDet (H.g b) (chartBackward j b x.2.1) (chartBackward j b x.2.2)≠0) :
    ∀ᶠ y:(ℝ×ℝ)×OriginalMarkedFrameState in 𝓝 (0,x),ContinuousAt (H.originalChartTransversePhaseFromMarkedState j W) y := by
  let e:=extChartAt STModel j
  let P:=H.originalChartTransversePhaseFromMarkedState j W
  let X:=fun y:(ℝ×ℝ)×OriginalMarkedFrameState => ClassificationInput.phaseIn j (P y).raw
  let q:((ℝ×ℝ)×OriginalMarkedFrameState):=(0,x)
  obtain ⟨_,hS,_,hN⟩:=H.other_end_actual_true_two_stage_tube_is_smooth_in_the_open_written_ambient_frame_state_with_its_own_original_metric
    j x W hx hW hPair hGram
  have hB:=H.other_end_actual_first_radial_pair_is_smooth_in_the_entire_open_written_marked_state_at_each_rest_input j x hx
  have hX:ContDiffAt ℝ 1 X q:=(hB.fst.prodMk hN).of_le (by simp)
  let U:= {w:(ℝ×ℝ)×OriginalMarkedFrameState | (P w).raw.1∈e.source}
  have hU:U∈𝓝 q:=by
    have hC:ContinuousAt (fun z:(ℝ×ℝ)×OriginalMarkedFrameState => ((0:ℝ),z)) q:=continuousAt_const.prodMk continuousAt_id
    have hS':=hC.tendsto.eventually hS
    exact hS'.mono (fun _ hy => hy.1)
  have hI:interior U∈𝓝 q:=isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hU)
  filter_upwards [hI,hX.eventually (by norm_num)] with y hy hD
  have hN':U∈𝓝 y:=mem_interior_iff_mem_nhds.mp hy
  have hyy:y∈U:=mem_of_mem_nhds hN'
  have hs:(P y).raw.1∈e.source:=hyy
  have hWrite:=original_horizon_phase_chart_write_continuousAt j (X y) (e.map_source hs)
  apply (hWrite.comp (f:=X) hD.continuousAt).congr_of_eventuallyEq
  filter_upwards [hN'] with u hu
  have hr:ClassificationInput.phaseOut j (X u)=(P u).raw:=ClassificationInput.phaseOut_in j hu
  exact (congrArg OriginalHorizonPhase.mk hr).symm

theorem ClassificationInput.other_end_actual_the_transverse_phase_reconstructed_from_a_true_frame_is_its_actual_first_disk_event_and_own_canonical_null
    (H:ClassificationInput (M:=M) (S:=S)) (j:M) (γ:ℝ→M) (L W:(a:M)→TVec a)
    (E:Fin 2→ℝ→SpaceTimeModel) (t:ℝ) (hs:γ t∈(extChartAt STModel j).source) (w:ℝ×ℝ) :
    H.originalChartTransversePhaseFromMarkedState j W (w,writtenOriginalMarkedFrame γ L E j t)=
      (⟨(H.originalMarkedOrbitDisk γ E w t,H.originalMarkedOrbitTransverse γ L W E (w,t))⟩:OriginalHorizonPhase M):=by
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
    let F:=fun v:ℝ×ℝ => H.actualExpBase (a,D v)
    let K:=(H.generatorActualTransportEnd ((a,D w),l)).2
    let X:=mfderiv 𝓘(ℝ,ℝ×ℝ) STModel F w
    let N:=H.originalHorizonPhysicalTransverse (F w) K (X (1,0)) (X (0,1)) (W (F w))
    (⟨(F w,N)⟩:OriginalHorizonPhase M)
  exact (congrArg (fun a:M => Build a (originalMarkedScreenWrite j q) (chartBackward j (e.symm q.1.1) q.1.2)) hb).trans
    (congrArg₂ (Build (γ t)) hD hK)
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_the_native_transverse_phase_is_continuous_at_every_input_of_one_open_marked_room_about_the_true_rest_frame
#print axioms EMClassification.ClassificationInput.other_end_actual_the_transverse_phase_reconstructed_from_a_true_frame_is_its_actual_first_disk_event_and_own_canonical_null
