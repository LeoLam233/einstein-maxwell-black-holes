import TOD2_FORWARD_KN_ACTUAL_ONE_GENUINE_ORIGINAL_SMOOTH_KILLING_PRODUCT_AND_ITS_TRUE_POSITIVE_FUTURE_NORMAL_REGISTER_THE_FULL_PHYSICAL_MEAN_CURVATU_H2929AD7C0B_M114
import TOD2_FORWARD_KN_ACTUAL_THE_IMMERSION_MEAN_CURVATURE_OF_THE_PHYSICAL_HORIZONTAL_SECTION_IS_ITS_NATIVE_GAUSS_HESSIAN_TRACE_WITH_THE_TRUE_NORMAL__H0F55F8E975_M111
import TOD2_FORWARD_KN_ACTUAL_AN_ACTUAL_SMOOTH_PHYSICAL_IMMERSION_READS_THE_NORMAL_AND_EVERY_SOURCE_TANGENT_IN_ITS_GENUINE_AMBIENT_CHART_WITH_THE_UNALTERED_METRIC_AND_ORIGINAL_KILLING_CONTRACTION_M112
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic StationaryRicci ChartCovariance
open scoped Topology ContDiff Matrix BigOperators Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
local notation "E" => SpaceTimeModel
variable {M S Y:Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace Y]
  [ChartedSpace E M] [ChartedSpace SpaceModel S] [ChartedSpace SpaceModel Y]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [IsManifold CutModel ∞ Y]

omit [IsManifold CutModel ∞ Y] in
theorem kn_actual_the_same_true_stationary_horizontal_section_transports_its_actual_future_normal_lapse_and_zero_immersion_mean_curvature_into_any_real_Killing_Gauss_product_without_an_additional_chart_normal_or_scalar_read
    (H:ClassificationInput (M:=M) (S:=S)) (W:ℝ×Y≃H.actualOutsideOpen)
    (e:OpenPartialHomeomorph Y SpaceModel) (c:ℝ) (c0:c≠0)
    (ws:ContMDiff (RModel.prod CutModel) STModel ∞ W) (wi:ContMDiff STModel (RModel.prod CutModel) ∞ W.symm)
    (ec:ContMDiffOn CutModel NativeSpaceModel ∞ e e.source) (ei:ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target)
    (B:MetricField M) (bs:∀p:M,∀u v:TVec p,B p u v=B p v u)
    (Ω:Set E) (op:IsOpen Ω) (G:Cov2) (gs:∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) Ω)
    (sym:∀z:E,(G z).transpose=G z) (gl:∀z∈Ω,(G z).det<0)
    (τ:ℝ) (v:SpaceModel) (ev:v∈e.target) (hy:restTimeWrittenSlice τ v∈Ω)
    (η:(u:M)→TVec u):
    let y:=restTimeWrittenSlice τ v
    let s:=fun z:E=>(restMassActualProductChartRead W e c z).val
    let p:=s y
    let χ:=extChartAt STModel p
    let κ:=fun x:Y=>(W (c*τ,x)).val
    let k:=κ∘e.symm
    let j:=χ∘k
    let g:=coordTensor B p
    let n:=fun a:SpaceModel=>chartForward p (k a) (η (k a))
    let h:=restMassPhysicalSpatialBlock G y
    let N:=restMassTrueGraphLapse G y
    let K:=knActualNativeOriginalSliceCoordinateShape G y
    let b:= -B (s y) (η (s y)) (mfderiv NativeSpaceTimeModel STModel s y (eAxis 0))
    EqOn (restMassActualNativeSpacetimeTensorPull s B) G Ω → 0<h.det →
    B (k v) (η (k v)) (η (k v))= -1 →
    (∀u:SpaceModel,B (k v) (η (k v)) (mfderiv NativeSpaceModel STModel k v u)=0) → 0<b →
    N=b ∧ ∀m:ℝ,b≤m→actualGraphImmersionMaximalGauge g j n v=0→
      0<N ∧ N≤m ∧ Matrix.trace (h⁻¹*K)=0:=by
  intro y s p χ κ k j g n h N K b same det unit ortho bp
  let f:=χ∘s
  have TV:restActualGraphProjection y∈e.target:=(rest_actual_graph_projection_slice τ v).symm ▸ ev
  let O:=restActualGraphProjection ⁻¹' e.target
  have oo:IsOpen O:=e.open_target.preimage restActualGraphProjection.continuous
  have so:ContMDiffOn NativeSpaceTimeModel STModel ∞ s O:=(contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp_contMDiffOn (rest_mass_actual_product_chart_read_smooth W e c ws ei)
  have sc:ContMDiffAt NativeSpaceTimeModel STModel ∞ s y:=(so y TV).contMDiffAt (oo.mem_nhds TV)
  have eq:k=s∘restTimeWrittenSlice τ:=by
    funext a
    change (W (c*τ,e.symm a)).val=(W (c*((restTimeWrittenSlice τ a) 0),e.symm (restActualGraphProjection (restTimeWrittenSlice τ a)))).val
    rw [(rest_time_written_slice_reads τ a (0:Ix3)).1,rest_actual_graph_projection_slice]
  have ic:ContDiff ℝ ∞ (restTimeWrittenSlice τ):=contDiff_const.add restSpatialToSpaceTime.contDiff
  have kc:ContMDiffAt NativeSpaceModel STModel ∞ k v:=by
    rw [eq]
    exact sc.comp v (contMDiffAt_iff_contDiffAt.mpr ic.contDiffAt)
  have pk:k v=p:=congrFun eq v
  have src:p∈χ.source:=mem_extChartAt_source p
  have vs:k v∈χ.source:=by rw [pk];exact src
  have ac:ContMDiffAt STModel NativeSpaceTimeModel ∞ χ (k v):=by
    have aa:ContMDiffOn STModel NativeSpaceTimeModel ∞ χ χ.source:=by
      simpa only [χ,extChartAt_source] using (contMDiffOn_extChartAt:ContMDiffOn STModel NativeSpaceTimeModel ∞ (extChartAt STModel p) (chartAt E p).source)
    exact aa.contMDiffAt ((isOpen_extChartAt_source p).mem_nhds vs)
  have jc:ContDiffAt ℝ 2 j v:=(contMDiffAt_iff_contDiffAt.mp (ac.comp v kc)).of_le (by simp)
  have sp:=kn_actual_a_true_regular_native_stationary_product_generates_its_full_original_ambient_metric_jets_connection_and_Lorentz_signature_in_the_native_chart_of_the_matching_physical_event_without_a_second_regularity_assumption H W e c c0 ws wi ec ei B bs Ω op G gs gl y hy TV same
  have atP:j v=χ p:=congrArg χ pk
  have cm:MetricConnectionAt g (j v):=by rw [atP];exact sp.1
  have space:=( kn_actual_charting_one_genuine_immersion_preserves_the_physical_normal_slot_against_every_true_tangent_and_the_whole_Killing_column_in_any_source_dimension B k v p vs (kc.mdifferentiableAt (by simp)) (η (k v)))
  have time:=( kn_actual_charting_one_genuine_immersion_preserves_the_physical_normal_slot_against_every_true_tangent_and_the_whole_Killing_column_in_any_source_dimension B s y p src (sc.mdifferentiableAt (by simp)) (η (s y)))
  let η₀:=n v
  have nu:chartB g (j v) η₀ η₀= -1:=(space.1 _).trans unit
  have nh(i:Ix3):chartB g (j v) η₀ (fderiv ℝ j v (endUnitAxis i))=0:=(space.2 _).trans (ortho _)
  have nmem:η₀=chartForward p (s y) (η (s y)):=congrArg (fun a:M=>chartForward p a (η a)) pk
  have tb: -chartB g (j v) η₀ (fderiv ℝ f y (eAxis 0))=b:=by
    rw [atP,nmem]
    exact congrArg Neg.neg (time.2 (eAxis 0))
  obtain ⟨nb,law⟩:=kn_actual_in_an_actual_original_section_product_the_physical_mean_curvature_trace_and_positive_normal_lapse_determine_the_native_maximal_Gauss_trace_the_same_lapse_and_whole_shape_without_a_separate_chart_registration_or_independent_jets H W e c c0 ws wi ec ei B bs Ω op G gs sym gl τ v ev hy η₀ same det nu nh (tb.symm ▸ bp)
  refine ⟨nb.symm.trans tb,?_⟩
  intro m contact mx
  have Gm:=kn_actual_the_genuine_section_maximal_gauge_is_exactly_the_canonical_ambient_metric_Hessian_trace_in_every_real_physical_chart_and_uses_only_the_original_normal_at_its_point g j n v cm jc
  obtain ⟨np,ub,_,_,fin⟩:=law m (tb.symm ▸ contact) (Gm.2.2.symm.trans mx)
  exact ⟨np,ub,fin⟩
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_same_true_stationary_horizontal_section_transports_its_actual_future_normal_lapse_and_zero_immersion_mean_curvature_into_any_real_Killing_Gauss_product_without_an_additional_chart_normal_or_scalar_read
