import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_INVERSE_KILLING_PRODUCT_PAYS_THE_TRUE_AMBIENT_METRIC_JET_LORENTZ_SIGNATURE_AND_CONNECTION_OF_THE_GLOBAL_HO_H9BF0D24593_M112
import TOD2_FORWARD_KN_ACTUAL_THE_GENUINE_MEAN_CURVATURE_OF_THE_SAME_SECTION_IN_ANY_NONLINEAR_PHYSICAL_CHART_VANISHES_EXACTLY_WHEN_THE_TRUE_KILLING_R_HA70B16D7F8_M112
import TOD2_FORWARD_KN_ACTUAL_THE_REAL_UNIT_NORMAL_AND_POSITIVE_KILLING_LAPSE_OF_A_GENUINE_SPACELIKE_SECTION_ARE_EXACTLY_THE_PUSHFORWARD_OF_THE_CANON_HDBA6B5F58A_M110
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic StationaryRicci ChartCovariance SpinClifford
open scoped Topology ContDiff Matrix BigOperators Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
local notation "E" => SpaceTimeModel
variable {M S Y:Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace Y]
  [ChartedSpace E M] [ChartedSpace SpaceModel S] [ChartedSpace SpaceModel Y]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [IsManifold CutModel ∞ Y]

omit [IsManifold CutModel ∞ Y] in
theorem kn_actual_in_an_actual_original_section_product_the_physical_mean_curvature_trace_and_positive_normal_lapse_determine_the_native_maximal_Gauss_trace_the_same_lapse_and_whole_shape_without_a_separate_chart_registration_or_independent_jets
    (H:ClassificationInput (M:=M) (S:=S)) (W:ℝ×Y≃H.actualOutsideOpen)
    (e:OpenPartialHomeomorph Y SpaceModel) (c:ℝ) (c0:c≠0)
    (ws:ContMDiff (RModel.prod CutModel) STModel ∞ W) (wi:ContMDiff STModel (RModel.prod CutModel) ∞ W.symm)
    (ec:ContMDiffOn CutModel NativeSpaceModel ∞ e e.source) (ei:ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target)
    (B:MetricField M) (bs:∀p:M,∀u v:TVec p,B p u v=B p v u)
    (Ω:Set E) (op:IsOpen Ω) (G:Cov2) (gs:∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) Ω)
    (sym:∀z:E,(G z).transpose=G z) (gl:∀z∈Ω,(G z).det<0)
    (τ:ℝ) (v:SpaceModel) (ev:v∈e.target) (hy:restTimeWrittenSlice τ v∈Ω) (η:E):
    let y:=restTimeWrittenSlice τ v
    let s:=fun z:E=>(restMassActualProductChartRead W e c z).val
    let p:=s y
    let χ:=extChartAt STModel p
    let f:=χ∘s
    let κ:=fun x:Y=>(W (c*τ,x)).val
    let j:=χ∘(κ∘e.symm)
    let g:=coordTensor B p
    let h:=restMassPhysicalSpatialBlock G y
    let ds:=fun i:Ix3=>fderiv ℝ j v (endUnitAxis i)
    let hs:SpinRealMatrix:=fun i k=>chartB g (j v) (ds i) (ds k)
    let II:SpinRealMatrix:=fun i k=> -chartB g (j v) η
      (chartGamma g (j v) (ds i) (ds k)+fderiv ℝ (fun w=>fderiv ℝ j w (endUnitAxis k)) v (endUnitAxis i))
    let N:=restMassTrueGraphLapse G y
    let K:=knActualNativeOriginalSliceCoordinateShape G y
    let b:= -chartB g (j v) η (fderiv ℝ f y (eAxis 0))
    EqOn (restMassActualNativeSpacetimeTensorPull s B) G Ω → 0<h.det →
    chartB g (j v) η η= -1 → (∀i:Ix3,chartB g (j v) η (ds i)=0) → 0<b →
    b=N ∧ ∀m:ℝ,b≤m→Matrix.trace (hs⁻¹*II)=0→
      0<N ∧ N≤m ∧ h=hs ∧ II=K ∧ Matrix.trace (h⁻¹*K)=0:=by
  intro y s p χ f κ j g h ds hs II N K b same det unit orth bp
  have ey:restActualGraphProjection y∈e.target:=(rest_actual_graph_projection_slice τ v).symm ▸ ev
  have ps:p∈χ.source:=mem_extChartAt_source p
  obtain ⟨V,vo,yv,_,cs,_,ju,coord⟩:=rest_mass_actual_product_native_true_ambient_window
    (H:=H) W e c c0 ws wi ec ei y ey p ps
  have src:MetricConnectionAt g (f y) ∧ (g (f y)).det<0 ∧ MetricJetAt g (f y):=by
    obtain ⟨con,lor,jet,_⟩:=kn_actual_a_true_regular_native_stationary_product_generates_its_full_original_ambient_metric_jets_connection_and_Lorentz_signature_in_the_native_chart_of_the_matching_physical_event_without_a_second_regularity_assumption H W e c c0 ws wi ec ei B bs Ω op G gs gl y hy ey same
    exact ⟨con,lor,jet⟩
  have eq:G=ᶠ[𝓝 y](actualCoordinatePull f g):=by
    filter_upwards [vo.mem_nhds yv,op.mem_nhds hy] with z va wa
    exact (same wa).symm.trans (coord B va)
  have jsrc:j=ᶠ[𝓝 v](f∘restTimeWrittenSlice τ):=by
    apply Filter.Eventually.of_forall
    intro u
    change χ (W (c*τ,e.symm u)).val=χ (W (c*(restTimeWrittenSlice τ u) 0,e.symm (restActualGraphProjection (restTimeWrittenSlice τ u)))).val
    rw [(rest_time_written_slice_reads τ u (0:Ix3)).1,rest_actual_graph_projection_slice]
  obtain ⟨st,col,_⟩:=kn_actual_the_genuine_two_jet_of_any_original_physical_section_which_is_the_zero_clock_in_a_Killing_chart_is_exactly_its_three_true_spatial_columns_and_its_full_spatial_Hessian_without_a_linear_chart_assumption f V vo (cs.of_le (by simp)) j τ v yv jsrc
  have law:=kn_actual_for_the_genuine_two_jet_of_the_same_spacelike_slice_in_an_arbitrary_nonlinear_original_product_chart_the_physical_normal_mean_curvature_vanishes_if_and_only_if_the_true_native_inverse_spatial_Gram_trace_of_Kslice_is_zero g G f V vo (cs.of_le (by simp)) j τ v yv jsrc η eq (ju y yv) src.1 src.2.1 src.2.2 det unit orth
  have symG(x:E)(i k:Ix4):G x i k=G x k i:=congrFun (congrFun (sym x) k) i
  have conn:=actual_genericChartMetricConnectionAt G Ω op gs symG (fun z hz=>(gl z hz).ne) y hy
  have symOld(a d:E):chartB g (f y) a d=chartB g (f y) d a:=src.1.symm a d
  have nn:chartB g (f y) η η= -1:=st ▸ unit
  have per(i:Ix3):chartB g (f y) η (fderiv ℝ f y (eAxis i.succ))=0:=by rw [←col i,←st];exact orth i
  have bb: b= -chartB g (f y) η (fderiv ℝ f y (eAxis 0)):=by change -chartB g (j v) η _=_;rw [st]
  have npos: 0< -chartB g (f y) η (fderiv ℝ f y (eAxis 0)):=bb ▸ bp
  have read:=kn_actual_an_arbitrary_true_spacelike_section_future_unit_normal_and_its_positive_stationary_lapse_identically_equal_the_canonical_true_graph_lapse_and_the_pushforward_normal_in_every_one_of_its_genuine_charts g G f y η ((cs.contDiffAt (vo.mem_nhds yv)).differentiableAt (by simp)) eq.self_of_nhds conn (gl _ hy) det symOld nn per npos
  have be:b=N:=bb.trans read.1
  refine ⟨be,?_⟩
  intro m contact max
  have BKe:II=K:=by
    have both:N • II=N • K:=by simpa only [be] using (show N • II=b • K from law.2.2.2.1)
    ext i k
    exact mul_left_cancel₀ law.2.2.1.ne' (congrArg (fun A:SpinRealMatrix=>A i k) both)
  exact ⟨law.2.2.1,be ▸ contact,law.1,BKe,law.2.2.2.2.mp max⟩
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_in_an_actual_original_section_product_the_physical_mean_curvature_trace_and_positive_normal_lapse_determine_the_native_maximal_Gauss_trace_the_same_lapse_and_whole_shape_without_a_separate_chart_registration_or_independent_jets
