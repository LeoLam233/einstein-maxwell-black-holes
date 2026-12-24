import TOD6_OTHER_END_ACTUAL_C30R_EACH_REGISTERED_ORIGINAL_CORNER_FOOT_CHART_OWNS_THE_NONZERO_ACTUAL_NULL_RAY_AND_VELOCITY_OF_ITS_OUTGOING_CLOCK_R2
import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_TRANSVERSE_PLANE_FINRANK
import TOD2_REALIZATION_ACTUAL_WRITTEN_PHYSICAL_PULL_BY_NATIVE_COLUMNS_R2
import GEODESIC_ACTUAL_IMMERSION_KOSZUL_R6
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

namespace ClassificationInput.OriginalOneSideCornerJetBox.ActualPhysicalFootChart
theorem each_true_corner_foot_writer_is_really_a_rank_three_immersion_in_its_original_physical_chart_and_its_clock_annihilates_all_tangent_vectors_on_the_original_closed_side
    [MeasurableSpace M][BorelSpace M]{H:ClassificationInput (M:=M) (S:=S)}{p:M}{D:H.OriginalOneSideCornerJetBox p}{b:Bool}{U:Set M}(A:D.ActualPhysicalFootChart b U):
    let V:=OriginalCornerTransversePlane D.axis;let E:=V×ℝ;let e:=extChartAt STModel p;let j:=e∘A.flow
    ∀ᶠ v:E in 𝓝 0,A.flow v∈e.source ∧ ContDiffAt ℝ ∞ j v ∧ Injective (fderiv ℝ j v) ∧
      (0≤v.2→∀w:E,immersionMetric (coordTensor H.g p) j v w (0,1)=0):=by
  intro V E e j
  let I:=𝓘(ℝ,E)
  let R:SpaceTimeModel→E:=A.read∘e.symm
  have ft:Tendsto A.flow (𝓝 (0:E)) (𝓝 p):=by
    have v:=A.flow_smooth.self_of_nhds.continuousAt.tendsto
    rw [A.flow_zero] at v;exact v
  have es:=ft.eventually ((isOpen_extChartAt_source (I:=STModel) p).mem_nhds (mem_extChartAt_source p))
  have inverse:R∘j=ᶠ[𝓝 (0:E)]id:=by
    filter_upwards [es,A.read_flow] with v ev r
    change A.read (e.symm (e (A.flow v)))=v
    rwa [e.left_inv ev]
  have sideAng:∀ᶠ v:E in 𝓝 0,v.1∈ball (0:V) A.width:=(continuous_fst.tendsto (0:E)).eventually (isOpen_ball.mem_nhds (mem_ball_self A.positive_width))
  have sideTime:∀ᶠ v:E in 𝓝 0,v.2<A.width:=(continuous_snd.tendsto (0:E)).eventually (Iio_mem_nhds A.positive_width)
  filter_upwards [A.flow_smooth,es,ft.eventually A.read_smooth,eventually_eventually_nhds.mpr inverse,sideAng,sideTime] with v fs ev rs undo ang band
  change A.flow v∈e.source at ev
  change R∘j=ᶠ[𝓝 v] id at undo
  have ed:ContMDiffAt STModel STModel ∞ e (A.flow v):=contMDiffAt_extChartAt' (by simpa only [e,extChartAt_source] using ev)
  have js:ContDiffAt ℝ ∞ j v:=contMDiffAt_iff_contDiffAt.mp (ed.comp v fs)
  have target:j v∈e.target:=e.map_source ev
  have back:ContMDiffAt STModel STModel ∞ e.symm (j v):=(contMDiffOn_extChartAt_symm p).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds target)
  have same:e.symm (j v)=A.flow v:=e.left_inv ev
  have rs':ContMDiffAt STModel I ∞ A.read (e.symm (j v)):=same.symm ▸ rs
  have rd:DifferentiableAt ℝ R (j v):=(contMDiffAt_iff_contDiffAt.mp (rs'.comp (j v) back)).differentiableAt (by simp)
  have dj:DifferentiableAt ℝ j v:=js.differentiableAt (by simp)
  have one:fderiv ℝ R (j v) ∘L fderiv ℝ j v=ContinuousLinearMap.id ℝ E:=by
    rw [←fderiv_comp v rd dj,undo.fderiv_eq,fderiv_id]
  have inject:Injective (fderiv ℝ j v):=by
    intro a c eq
    have read(w:E):fderiv ℝ R (j v) (fderiv ℝ j v w)=w:=congrArg (fun L:E→L[ℝ]E=>L w) one
    exact (read a).symm.trans ((congrArg (fderiv ℝ R (j v)) eq).trans (read c))
  refine ⟨ev,js,inject,?_⟩
  intro pos w
  have actual(t:E):fderiv ℝ j v t=chartForward p (A.flow v) (mfderiv I STModel A.flow v t):=by
    rw [show j=e∘A.flow from rfl,←mfderiv_eq_fderiv,mfderiv_comp v (ed.mdifferentiableAt (by simp)) (fs.mdifferentiableAt (by simp))]
    rfl
  let K:E:=(0,1)
  change chartB (coordTensor H.g p) (j v) (fderiv ℝ j v w) (fderiv ℝ j v K)=0
  rw [chartB_symm H.g H.lorentz p (j v) (fderiv ℝ j v w) (fderiv ℝ j v K)]
  change chartB (coordTensor H.g p) (e (A.flow v)) (fderiv ℝ j v K) (fderiv ℝ j v w)=0
  rw [ConverseGlue.actual_coordTensor_bilinear_uses_exact_backward_tangents H.g p (A.flow v) ev,actual K,actual w,chartBackward_forward p _ ev,chartBackward_forward p _ ev]
  exact (A.true_metric v.1 ang v.2 ⟨pos,band.le⟩).1 w
end ClassificationInput.OriginalOneSideCornerJetBox.ActualPhysicalFootChart
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.ActualPhysicalFootChart.each_true_corner_foot_writer_is_really_a_rank_three_immersion_in_its_original_physical_chart_and_its_clock_annihilates_all_tangent_vectors_on_the_original_closed_side
