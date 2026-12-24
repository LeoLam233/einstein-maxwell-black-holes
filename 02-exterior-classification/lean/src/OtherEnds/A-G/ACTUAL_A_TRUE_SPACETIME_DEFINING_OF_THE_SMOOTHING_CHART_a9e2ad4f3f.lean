import TOD6_OTHER_END_ACTUAL_LOCAL_PHYSICAL_SPACELIKE_KERNEL_NORMALIZES_ANY_SELECTED_NULL_FACE_CUT_JET_R2
import TOD4_TOD5_S1_ACTUAL_THE_TRUE_SMOOTHED_FINITE_FACE_OWNS_ITS_AMBIENT_DEFINING_FUNCTION_AND_POSITIVE_NULL_DIFFERENTIAL_R2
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

theorem ClassificationInput.OriginalOneSideCornerJetBox.the_original_ambient_spacelike_defining_function_produced_in_any_S1_temporal_room_can_be_read_in_the_selected_corner_chart_and_normalized_on_its_two_actual_null_axes
    [MeasurableSpace M] [BorelSpace M] {H:ClassificationInput (M:=M) (S:=S)} {p:M} (D:H.OriginalOneSideCornerJetBox p)
    (ft:FutureTimelike H.g H.timeDirection p (chartBackward p p (D.frame (1,0)))) (K:Set M)
    (ρ:M→ℝ)(sm:ContMDiffAt STModel RModel ∞ ρ p)(rz:ρ p=0)(real:∀ᶠ y in 𝓝 p,ρ y=0↔y∈K)
    (sp:∀w:TVec p,w≠0→mfderiv STModel RModel ρ p w=0→0<H.g p w w):
    let e:=extChartAt STModel p;let z:=e p
    ∃θ:SpaceTimeModel→ℝ,θ z=0 ∧ ContDiffAt ℝ ∞ θ z ∧
      fderiv ℝ θ z (D.nativeCornerSheetNullAxis D.upperSpatialContinuation 0)=1 ∧
      fderiv ℝ θ z (-D.nativeCornerSheetNullAxis D.lowerSpatialContinuation 0)<0 ∧
      (∀w:SpaceTimeModel,w≠0→fderiv ℝ θ z w=0→0<chartB (coordTensor H.g p) z w w) ∧
      ∀ᶠ w in 𝓝 z,θ w=0↔e.symm w∈K:=by
  intro e z
  let f:=ρ ∘ e.symm
  have ps:p∈e.source:=mem_extChartAt_source p
  have tg:z∈e.target:=e.map_source ps
  have ep:e.symm z=p:=e.left_inv ps
  have ec:ContMDiffAt STModel STModel ∞ e.symm z:=(contMDiffOn_extChartAt_symm (n:=∞) p).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds tg)
  have at0:ContMDiffAt STModel RModel ∞ ρ (e.symm z):=ep.symm ▸ sm
  have fc:ContDiffAt ℝ ∞ f z:=contMDiffAt_iff_contDiffAt.mp (at0.comp z ec)
  have ft0:f z=0:=by change ρ (e.symm z)=0;rw [ep];exact rz
  have jet(w:SpaceTimeModel):fderiv ℝ f z w=mfderiv STModel RModel ρ p (chartBackward p p w):=by
    have j:=mfderiv_comp_apply z (at0.mdifferentiableAt (by simp)) (ec.mdifferentiableAt (by simp)) w
    rw [mfderiv_eq_fderiv] at j
    change fderiv ℝ f z w=mfderiv STModel RModel ρ (e.symm z) (chartBackward p p w) at j
    rw [ep] at j;exact j
  have sc(w:SpaceTimeModel)(nz:w≠0)(hit:fderiv ℝ f z w=0):0<chartB (coordTensor H.g p) z w w:=by
    have non:chartBackward p p w≠0:=by
      intro n
      have a:=congrArg (chartForward p p) n
      rw [chartForward_backward p p ps,map_zero] at a
      exact nz a
    have null:mfderiv STModel RModel ρ p (chartBackward p p w)=0:=(jet w).symm.trans hit
    rw [show z=extChartAt STModel p p from rfl,chartB_read_at_source _ p p ps]
    exact sp _ non null
  have en:Tendsto e.symm (𝓝 z) (𝓝 p):=by simpa only [ep] using ec.continuousAt.tendsto
  exact D.any_actual_side_specific_cut_with_a_spacelike_physical_defining_kernel_has_its_own_normalized_defining_function_reading_one_on_the_upper_null_and_strictly_negative_on_the_lower_outgoing_null_without_an_orientation_input ft K f ft0 fc sc (en.eventually real)
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.the_original_ambient_spacelike_defining_function_produced_in_any_S1_temporal_room_can_be_read_in_the_selected_corner_chart_and_normalized_on_its_two_actual_null_axes
