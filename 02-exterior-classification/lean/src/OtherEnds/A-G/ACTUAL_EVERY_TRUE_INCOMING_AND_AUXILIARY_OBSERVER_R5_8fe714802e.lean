import TOD6_OTHER_END_ACTUAL_THE_NATIVE_TWO_STAGE_SCREEN_TUBE_FROM_ITS_ACTUAL_EXPONENTIAL_PARALLEL_GENERATOR_TRUE_SPATIAL_COLUMNS_AND_CANONICAL_NULL_TRANSVERSE_IS_JOINTLY_SMOOTH_AT_EVERY_INCOMING_FRAME_R5
import TOD6_OTHER_END_ACTUAL_THE_REAL_OBSERVER_NORMALIZED_SPACETIME_ORBIT_AND_TWO_ACTUAL_SCREEN_VECTORS_FOLLOW_ONE_SMOOTH_NATIVE_TANGENT_FRAME_EQUATION_READING_KAPPA_FROM_THE_SAME_PHYSICAL_DUAL
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

def originalMarkedScreenRead (u w:SpaceTimeModel) : (ℝ×ℝ)→L[ℝ]SpaceTimeModel :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight u+(ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w

def originalMarkedScreenWrite (j:M) (q:OriginalMarkedFrameState) : (ℝ×ℝ)→L[ℝ]SpaceTimeModel :=
  (chartBackward j ((extChartAt STModel j).symm q.1.1)).comp (originalMarkedScreenRead q.2.1 q.2.2)

/-- An actual chart on the ambient marked data provides the smooth parameter
family for the compact-fiber argument. The compact fiber itself need not
carry any differentiable structure and its observer-normalized generator
is never extended as a smooth spacetime field. -/
theorem ClassificationInput.other_end_actual_true_two_stage_tube_is_smooth_in_the_open_written_ambient_frame_state_with_its_own_original_metric
    (H:ClassificationInput (M:=M) (S:=S)) (j:M) (x:OriginalMarkedFrameState)
    (W:(p:M)→TVec p) (hx:x.1.1∈(extChartAt STModel j).target)
    (hW:∀ v∈(extChartAt STModel j).target,ContDiffAt ℝ ∞ (writtenTime W j) v)
    (hPair:let b:=(extChartAt STModel j).symm x.1.1
      H.g b (chartBackward j b x.1.2) (W b)≠0)
    (hGram:let b:=(extChartAt STModel j).symm x.1.1
      horizonScreenGramDet (H.g b) (chartBackward j b x.2.1) (chartBackward j b x.2.2)≠0) :
    let e:=extChartAt STModel j
    let b:=fun q:OriginalMarkedFrameState => e.symm q.1.1
    let D:=originalMarkedScreenWrite j
    let k:=fun q:OriginalMarkedFrameState => chartBackward j (b q) q.1.2
    let F:=fun (w:ℝ×ℝ) (q:OriginalMarkedFrameState) => H.actualExpBase (b q,D q w)
    let K:=fun r:(ℝ×ℝ)×OriginalMarkedFrameState => (H.generatorActualTransportEnd ((b r.2,D r.2 r.1),k r.2)).2
    let X:=fun (r:(ℝ×ℝ)×OriginalMarkedFrameState) (d:ℝ×ℝ) => mfderiv 𝓘(ℝ,ℝ×ℝ) STModel (fun w:ℝ×ℝ => F w r.2) r.1 d
    let N:=fun r:(ℝ×ℝ)×OriginalMarkedFrameState => H.originalHorizonPhysicalTransverse (F r.1 r.2) (K r) (X r (1,0)) (X r (0,1)) (W (F r.1 r.2))
    let Ψ:=fun v:ℝ×((ℝ×ℝ)×OriginalMarkedFrameState) => H.actualExpBase (F v.2.1 v.2.2,v.1 • N v.2)
    Ψ (0,(0,x))=b x ∧ (∀ᶠ v in 𝓝 ((0:ℝ),((0:ℝ×ℝ),x)),F v.2.1 v.2.2∈e.source ∧ Ψ v∈e.source) ∧
      ContDiffAt ℝ ∞ (fun v:ℝ×((ℝ×ℝ)×OriginalMarkedFrameState) => e (Ψ v)) (0,(0,x)) ∧
      ContDiffAt ℝ ∞ (fun r:(ℝ×ℝ)×OriginalMarkedFrameState => chartForward j (F r.1 r.2) (N r)) (0,x) := by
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
  have hG: horizonScreenGramDet (H.g (b x)) (D x (1,0)) (D x (0,1))≠0:=by
    have h0 : D x (1,0)=chartBackward j (b x) x.2.1 := by
      change chartBackward j (b x) ((1:ℝ) • x.2.1+(0:ℝ) • x.2.2)=_
      rw [one_smul,zero_smul,add_zero]
    have h1 : D x (0,1)=chartBackward j (b x) x.2.2 := by
      change chartBackward j (b x) ((0:ℝ) • x.2.1+(1:ℝ) • x.2.2)=_
      rw [zero_smul,one_smul,zero_add]
    rw [h0,h1]
    exact hGram
  exact H.other_end_actual_native_two_stage_tube_of_the_real_incoming_frame_owns_its_full_smooth_joint_germ
    b D k W (1,0) (0,1) x j hs hb hB hD hk hW hPair hG

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_true_two_stage_tube_is_smooth_in_the_open_written_ambient_frame_state_with_its_own_original_metric
