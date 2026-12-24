import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_BOTH_CONTINUATIONS_SMOOTH_GERM
import TOD6_HORIZON_ACTUAL_CORNER_WRITTEN_SIGNED_HEIGHT_CONORMALS_EXACT_R4
import TOD6_HORIZON_ACTUAL_WRITTEN_GRADIENT_SMOOTH_R4
import TOD6_HORIZON_ACTUAL_AFFINE_METRIC_CONNECTION_SMOOTH_R2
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

namespace ClassificationInput.OriginalOneSideCornerJetBox
variable [MeasurableSpace M] [BorelSpace M] {H:ClassificationInput (M:=M) (S:=S)} {p:M}
def nativeCornerSheetHeight (D:H.OriginalOneSideCornerJetBox p) (h:SpaceModel→ℝ) (w:SpaceTimeModel):ℝ:=
  let v:=D.frame.symm (w-extChartAt STModel p p)
  v.1-h v.2
def nativeCornerSheetEvent (D:H.OriginalOneSideCornerJetBox p) (h:SpaceModel→ℝ) (x:SpaceModel):SpaceTimeModel:=
  extChartAt STModel p p+D.frame (h x,x)
def nativeCornerSheetNullAxis (D:H.OriginalOneSideCornerJetBox p) (h:SpaceModel→ℝ) (x:SpaceModel):SpaceTimeModel:=
  -chartGradient (coordTensor H.g p) (D.nativeCornerSheetHeight h) (D.nativeCornerSheetEvent h x)
def nativeSpatialNullAxis (D:H.OriginalOneSideCornerJetBox p) (h:SpaceModel→ℝ) (x:SpaceModel):SpaceModel:=
  (D.frame.symm (D.nativeCornerSheetNullAxis h x)).2

omit [MeasurableSpace M] [BorelSpace M] in
theorem both_selected_original_corner_heights_and_their_genuine_native_spatial_null_fields_are_smooth_on_a_single_shared_open_spatial_germ (D:H.OriginalOneSideCornerJetBox p):
    ∀ᶠ x in 𝓝 (0:SpaceModel),∀h∈({D.upperSpatialContinuation,D.lowerSpatialContinuation}:Set (SpaceModel→ℝ)),
      ContDiffAt ℝ ∞ h x ∧ ContDiffAt ℝ ∞ (D.nativeSpatialNullAxis h) x:=by
  let e:=extChartAt STModel p
  let z:=e p
  let G:=coordTensor H.g p
  let R:=originalCornerVerticalTrueRightInverse D.axis D.unit_axis
  let U:=R ⁻¹' D.room
  let L:=fun w:SpaceTimeModel=>D.frame.symm (w-z)
  let W:=e.target ∩ (fun w:SpaceTimeModel=>(L w).2) ⁻¹' U
  have ou:IsOpen U:=D.room_open.preimage R.continuous
  have zU:(0:SpaceModel)∈U:=by change R 0∈D.room;rw [map_zero];exact D.room0
  have ls:ContDiff ℝ ∞ L:=D.frame.symm.contDiff.comp (contDiff_id.sub contDiff_const)
  have ow:IsOpen W:=(isOpen_extChartAt_target p).inter (ou.preimage ls.snd.continuous)
  have zW:z∈W:=by
    refine ⟨e.map_source (mem_extChartAt_source p),?_⟩
    change (D.frame.symm (z-z)).2∈U
    rw [sub_self,map_zero];exact zU
  have pair:=D.physical_time_lip_eventually_reads_both_original_continuations.self_of_nhds
  have tt:D.timeActualLip 0=0:=by change D.bPlus (D.spatialActualLip 0)=0;rw [D.spatialActualLip_zero,D.hp0]
  have hu0:D.upperSpatialContinuation 0=0:=by simpa only [D.spatialActualLip_zero,tt] using pair.1.symm
  have hl0:D.lowerSpatialContinuation 0=0:=by simpa only [D.spatialActualLip_zero,tt] using pair.2.symm
  have make(h:SpaceModel→ℝ)(h0:h 0=0)(hs:ContDiffOn ℝ ∞ h U):
      ∀ᶠ x in 𝓝 (0:SpaceModel),ContDiffAt ℝ ∞ h x ∧ ContDiffAt ℝ ∞ (D.nativeSpatialNullAxis h) x:=by
    let f:=D.nativeCornerSheetHeight h
    let B:=D.nativeCornerSheetEvent h
    have fs:ContDiffOn ℝ ∞ f W:=ls.fst.contDiffOn.sub (hs.comp ls.snd.contDiffOn (fun _ hw=>hw.2))
    have grad:=horizon_written_gradient_smooth_on_regular_domain G ow (fun i j=>(actualWrittenMetric_coefficient_contDiffOn H.g H.g_smooth p i j).mono inter_subset_left)
      (fun u hu=>(actualWritten_lorentz_det_negative H.g H.lorentz p hu.1).ne) f fs
    have bj(x:SpaceModel)(hx:x∈U):ContDiffAt ℝ ∞ B x:=contDiffAt_const.add (D.frame.contDiff.contDiffAt.comp x ((hs.contDiffAt (ou.mem_nhds hx)).prodMk contDiffAt_id))
    have b0:B 0=z:=by change z+D.frame (h 0,0)=z;rw [h0,←Prod.zero_eq_mk,map_zero,add_zero]
    have region:∀ᶠ x in 𝓝 (0:SpaceModel),B x∈W:=(bj 0 zU).continuousAt.eventually (ow.mem_nhds (b0.symm ▸ zW))
    filter_upwards [ou.mem_nhds zU,region] with x hx rx
    have g:ContDiffAt ℝ ∞ (chartGradient G f) (B x):=grad.contDiffAt (ow.mem_nhds rx)
    exact ⟨hs.contDiffAt (ou.mem_nhds hx),(D.frame.symm.contDiff.contDiffAt.comp x (g.comp x (bj x hx)).neg).snd⟩
  have us:ContDiffOn ℝ ∞ D.upperSpatialContinuation U:=(D.jp_smooth.comp R.contDiff.contDiffOn (fun _ hx=>hx)).fst
  have ls':ContDiffOn ℝ ∞ D.lowerSpatialContinuation U:=(D.jq_smooth.comp R.contDiff.contDiffOn (fun _ hx=>hx)).fst
  filter_upwards [make _ hu0 us,make _ hl0 ls'] with x ax bx
  intro h hh
  rcases (show h=D.upperSpatialContinuation ∨ h=D.lowerSpatialContinuation from by simpa only [mem_insert_iff,mem_singleton_iff] using hh) with rfl|rfl
  · exact ax
  · exact bx
end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.both_selected_original_corner_heights_and_their_genuine_native_spatial_null_fields_are_smooth_on_a_single_shared_open_spatial_germ
