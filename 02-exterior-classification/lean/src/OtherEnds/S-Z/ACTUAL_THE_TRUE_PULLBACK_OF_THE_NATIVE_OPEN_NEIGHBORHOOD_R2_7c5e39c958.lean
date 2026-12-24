import TOD6_HORIZON_ACTUAL_WRITTEN_GRADIENT_SMOOTH_R4
import TOD4_ORIGINAL_KILLING_COVECTOR
import TOD2_NORM_ACTUAL_KILLING_FLOW_R2
import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_COMPLETE_STATIONARY_FLOW_READ_IN_ANY_ONE_ACTUAL_CHART_HAS_ITS_TRUE_PHYSICAL_KILLING_VELOCITY_AT_EVERY_NATIVE_TIME_R3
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

theorem ClassificationInput.the_true_bilinear_pullback_of_the_original_metric_to_a_genuine_common_open_smooth_section_is_smooth_to_every_order_on_one_actual_neighborhood_simultaneously_for_all_native_vector_slots
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H:ClassificationInput (M:=M) (S:=S)) (Q:E→M) (b:E)
    (smooth:∀ᶠ y in 𝓝 b,ContMDiffAt 𝓘(ℝ,E) STModel ∞ Q y):
    ∀ᶠ y in 𝓝 b,∀u v:E,ContDiffAt ℝ ∞ (fun t=>H.g (Q t) (mfderiv 𝓘(ℝ,E) STModel Q t u) (mfderiv 𝓘(ℝ,E) STModel Q t v)) y:=by
  let p:=Q b
  let e:=extChartAt STModel p
  let J:=e ∘ Q
  let I:=𝓘(ℝ,E)
  have atP:Q b∈e.source:=mem_extChartAt_source p
  have inChart:∀ᶠ y in 𝓝 b,Q y∈e.source:=smooth.self_of_nhds.continuousAt.eventually ((isOpen_extChartAt_source p).mem_nhds atP)
  obtain ⟨O,sub,op,inside⟩:=_root_.mem_nhds_iff.mp (smooth.and inChart)
  have reg(x:E)(hx:x∈O):ContMDiffAt I STModel ∞ Q x ∧ Q x∈e.source:=sub hx
  have ce(x:E)(hx:x∈O):ContMDiffAt STModel STModel ∞ e (Q x):=contMDiffAt_extChartAt' (by simpa only [e,extChartAt_source] using (reg x hx).2)
  have js(x:E)(hx:x∈O):ContDiffAt ℝ ∞ J x:=contMDiffAt_iff_contDiffAt.mp ((ce x hx).comp x (reg x hx).1)
  have jO:ContDiffOn ℝ ∞ J O:=fun x hx=>(js x hx).contDiffWithinAt
  have ds:ContDiffOn ℝ ∞ (fderiv ℝ J) O:=jO.fderiv_of_isOpen op (by simp)
  have val(x:E)(hx:x∈O)(u:E):fderiv ℝ J x u=chartForward p (Q x) (mfderiv I STModel Q x u):=by
    have h:=mfderiv_comp_apply x ((ce x hx).mdifferentiableAt (by simp)) ((reg x hx).1.mdifferentiableAt (by simp)) u
    rwa [mfderiv_eq_fderiv] at h
  have eq(x:E)(hx:x∈O)(u v:E):H.g (Q x) (mfderiv I STModel Q x u) (mfderiv I STModel Q x v)=
      chartB (coordTensor H.g p) (J x) (fderiv ℝ J x u) (fderiv ℝ J x v):=by
    change _=chartB (coordTensor H.g p) (e (Q x)) _ _
    rw [chartB_read_at_source _ p (Q x) (reg x hx).2,val x hx u,val x hx v,chartBackward_forward p (Q x) (reg x hx).2,chartBackward_forward p (Q x) (reg x hx).2]
  filter_upwards [op.mem_nhds inside] with y hy
  intro u v
  have jy:ContDiffAt ℝ ∞ (fderiv ℝ J) y:=ds.contDiffAt (op.mem_nhds hy)
  have byG:ContDiffAt ℝ ∞ (chartB (coordTensor H.g p)) (J y):=(actualChartB_smooth H.g H.g_smooth p).contDiffAt ((isOpen_extChartAt_target p).mem_nhds (e.map_source (reg y hy).2))
  have slot(w:E):ContDiffAt ℝ ∞ (fun x=>fderiv ℝ J x w) y:=jy.clm_apply contDiffAt_const
  have smoothForm:ContDiffAt ℝ ∞ (fun x=>chartB (coordTensor H.g p) (J x) (fderiv ℝ J x u) (fderiv ℝ J x v)) y:=((byG.comp y (js y hy)).clm_apply (slot u)).clm_apply (slot v)
  apply smoothForm.congr_of_eventuallyEq
  filter_upwards [op.mem_nhds hy] with x hx
  exact eq x hx u v
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_true_bilinear_pullback_of_the_original_metric_to_a_genuine_common_open_smooth_section_is_smooth_to_every_order_on_one_actual_neighborhood_simultaneously_for_all_native_vector_slots
