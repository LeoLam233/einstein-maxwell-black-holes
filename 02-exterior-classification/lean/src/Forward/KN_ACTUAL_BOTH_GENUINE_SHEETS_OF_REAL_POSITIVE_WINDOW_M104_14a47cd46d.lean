import TOD2_FORWARD_KN_ACTUAL_ON_ANY_ORIGINAL_ORDINARY_HORIZON_SECTION_EVERY_PHYSICAL_NULL_TANGENT_ANNIHILATES_THE_ORIGINAL_MAXWELL_TWO_FORM_AND_ITS_TRUE_LOCAL_HODGE_ON_ALL_SECTION_TANGENTS_M103
import TOD2_FORWARD_KN_ACTUAL_A_ZERO_PHYSICAL_DUAL_MAXWELL_CONTRACTION_IN_ONE_GENUINE_ORIENTATION_GIVES_THE_ZERO_WRITTEN_DUAL_CONTRACTION_IN_EVERY_FIXED_SIGN_OF_THE_SAME_AMBIENT_CHART_M100
import TOD6_OTHER_END_ACTUAL_ACROSS_THE_REAL_POSITIVE_SIDE_EACH_OF_THE_TWO_ACTUAL_CORNER_SHEETS_HAS_ITS_OWN_NONNULL_GENERATOR_AND_THE_PROJECTED_SPATIAL_ODE_RECONSTRUCTS_THAT_SAME_PHYSICAL_NULL_VECTOR_R5
import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_TG_ON_SIDE_R2
import TOD6_ACTUAL_TIME_REVERSE_HORIZON_AND_RAY_REGION
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def knActualOriginalFiniteChartMaxwellRead (G F:Cov2) (dual:Bool) (s:ℝ):Cov2:=
  if dual then writtenFixedHodge G F s else F

theorem ClassificationInput.kn_actual_the_original_Faraday_form_on_any_smooth_native_parametrization_of_either_real_ordinary_horizon_sheet_annihilates_all_of_its_tangents_in_any_physical_null_column
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (A:E→SpaceTimeModel) (x:E) (u:E)
    (ad:DifferentiableAt ℝ A x) (target:A x∈(extChartAt STModel p).target) (dual:Bool) (sgn:ℝ):
    let e:=extChartAt STModel p
    let B:=e.symm ∘ A
    ((B x∈H.Hplus ∧ ∀ᶠ y in 𝓝 x,B y∈H.HplusClosed) ∨
     (B x∈H.Hminus ∧ ∀ᶠ y in 𝓝 x,B y∈H.HminusClosed)) →
    chartB (coordTensor H.g p) (A x) (fderiv ℝ A x u) (fderiv ℝ A x u)=0 →
    ∀v:E,chartB (knActualOriginalFiniteChartMaxwellRead (coordTensor H.g p) (coordTensor H.F p) dual sgn) (A x) (fderiv ℝ A x u) (fderiv ℝ A x v)=0:=by
  intro e B ordinary ng
  let L:=mfderiv 𝓘(ℝ,E) STModel B x
  have bs:B x∈e.source:=e.map_target target
  have hi:MDifferentiableOn STModel STModel e.symm e.target:=mdifferentiableOn_extChartAt_symm
  have bi:MDifferentiableAt STModel STModel e.symm (A x):=(hi _ target).mdifferentiableAt ((isOpen_extChartAt_target p).mem_nhds target)
  have ma:MDifferentiableAt 𝓘(ℝ,E) STModel A x:=mdifferentiableAt_iff_differentiableAt.mpr ad
  have bd:MDifferentiableAt 𝓘(ℝ,E) STModel B x:=bi.comp x ma
  have near:∀ᶠ y in 𝓝 x,A y∈e.target:=ad.continuousAt.eventually ((isOpen_extChartAt_target p).mem_nhds target)
  have eq:(e∘B)=ᶠ[𝓝 x] A:=near.mono fun _ hy=>e.right_inv hy
  have ed:MDifferentiableAt STModel STModel e (B x):=mdifferentiableAt_extChartAt (I:=STModel) (x:=p) (by simpa only [e,extChartAt_source] using bs)
  have form(F:MetricField M) (w v:E):
      chartB (coordTensor F p) (A x) (fderiv ℝ A x w) (fderiv ℝ A x v)=F (B x) (L w) (L v):=by
    have r(t:E):fderiv ℝ A x t=chartForward p (B x) (L t):=by
      rw [←eq.fderiv_eq,←mfderiv_eq_fderiv,mfderiv_comp x ed bd];rfl
    rw [r w,r v,←show e (B x)=A x from e.right_inv target,chartB_read_at_source F p (B x) bs,chartBackward_forward p (B x) bs,chartBackward_forward p (B x) bs]
  have n:H.g (B x) (L u) (L u)=0:=(form H.g u u).symm.trans ng
  intro v
  let O:=horizon_local_chart_orientation (B x)
  have ob:(extChartAt STModel p).symm (A x)∈(extChartAt STModel (B x)).source:=mem_extChartAt_source (B x)
  have physical:H.F (B x) (L u) (L v)=0 ∧ actualOrientedDual O H.g H.F (B x) (L u) (L v)=0:=by
    rcases ordinary with ⟨o,f⟩|⟨o,f⟩
    · exact (H.kn_actual_every_smooth_parametrization_of_the_real_ordinary_future_sheet_reads_its_two_original_Maxwell_contractions_as_zero_against_any_single_null_column_without_a_separate_screen_or_an_input_Ricci_row B x u o bd f n v)
    · let K:=H.horizonTimeReverse
      have ko:B x∈K.Hplus:=⟨H.horizonTimeReverse_future_horizon.symm ▸ o.1,H.horizonTimeReverse_chronoFuture.symm ▸ o.2⟩
      have kf:∀ᶠ y in 𝓝 x,B y∈K.HplusClosed:=by change ∀ᶠ y in 𝓝 x,B y∈H.horizonTimeReverse.HplusClosed;rw [H.horizonTimeReverse_future_horizon];exact f
      exact (K.kn_actual_every_smooth_parametrization_of_the_real_ordinary_future_sheet_reads_its_two_original_Maxwell_contractions_as_zero_against_any_single_null_column_without_a_separate_screen_or_an_input_Ricci_row B x u ko bd kf n v)
  cases dual with
  | false => exact (form H.F u v).trans physical.1
  | true =>
    exact kn_actual_zero_of_an_original_oriented_dual_against_two_written_tangents_vanishes_for_every_fixed_native_Hodge_sign_without_extending_the_given_orientation_to_the_other_sheet H.g H.F H.lorentz O p (A x) (fderiv ℝ A x u) (fderiv ℝ A x v) target ob ((form (actualOrientedDual O H.g H.F) u v).trans physical.2) sgn

namespace ClassificationInput.OriginalOneSideCornerJetBox
variable [MeasurableSpace M] [BorelSpace M]
variable {H:ClassificationInput (M:=M) (S:=S)} {p:M}

theorem kn_actual_each_original_sheet_in_one_true_positive_outer_corner_chamber_annihilates_its_own_native_null_axis_in_the_same_physical_Faraday_form_against_all_spatial_parameters
    (D:H.OriginalOneSideCornerJetBox p) (x:SpaceModel) (wx:x∈D.physicalSpatialJetWindow) (dual:Bool) (sgn:ℝ):
    ∀h∈({D.upperSpatialContinuation,D.lowerSpatialContinuation}:Set (SpaceModel→ℝ)),∀u:SpaceModel,
    chartB (knActualOriginalFiniteChartMaxwellRead (coordTensor H.g p) (coordTensor H.F p) dual sgn) (D.nativeCornerSheetEvent h x) (D.nativeCornerSheetNullAxis h x)
      (fderiv ℝ (D.nativeCornerSheetEvent h) x u)=0:=by
  let e:=extChartAt STModel p
  let W:=D.physicalSpatialJetWindow
  let map:=fun (s:ℝ×SpaceModel)=>e.symm (e p+D.frame s)
  have sides(y:SpaceModel) (hy:y∈W):
      e.symm (D.nativeCornerSheetEvent D.upperSpatialContinuation y)∈H.Hplus ∧
      e.symm (D.nativeCornerSheetEvent D.lowerSpatialContinuation y)∈H.Hminus:=by
    obtain ⟨hr,gap⟩:=D.same_box_actual_positive_spatial_window_read y hy
    obtain ⟨hu,hl,hm⟩:=D.heights y hr
    have lt1:D.bMinus y<(D.bMinus y+D.bPlus y)/2:=by linarith
    have lt2:(D.bMinus y+D.bPlus y)/2<D.bPlus y:=by linarith
    have mid:map ((D.bMinus y+D.bPlus y)/2,y)∈H.outside:=(D.actual _ hm).1.mpr ⟨lt1,lt2⟩
    obtain ⟨past,future⟩:=H.original_wedge_positive_fiber_has_visible_horizons map (D.bMinus y) (D.bPlus y) y mid (D.vertical _ _ _ hl hm lt1) (D.vertical _ _ _ hm hu lt2)
    obtain ⟨up,lo,_,_,_,_,_⟩:=D.the_genuine_positive_spatial_window_reads_both_original_sheet_heights_their_true_differentials_the_real_chart_domain_and_the_two_actual_horizon_points y hy
    change map (D.upperSpatialContinuation y,y)∈H.Hplus ∧ map (D.lowerSpatialContinuation y,y)∈H.Hminus
    rw [up.self_of_nhds,lo.self_of_nhds]
    exact ⟨⟨(D.actual _ hu).2.1.mpr rfl,future⟩,⟨(D.actual _ hl).2.2.mpr rfl,past⟩⟩
  have win:∀ᶠ y in 𝓝 x,y∈W:=D.physical_spatial_jet_window_actual_open.mem_nhds wx
  obtain ⟨up,lo,_,_,_,_,_⟩:=D.the_genuine_positive_spatial_window_reads_both_original_sheet_heights_their_true_differentials_the_real_chart_domain_and_the_two_actual_horizon_points x wx
  obtain ⟨⟨gu,_⟩,⟨gl,_⟩⟩:=D.physical_spatial_jet_window_matches_both_original_jets x wx
  intro h sel v
  obtain ⟨target,_,null,rd⟩:=D.inside_its_actual_selected_open_side_both_physical_horizon_graphs_have_nonzero_null_axes_and_their_native_spatial_flows_have_the_exact_ambient_tangent x wx h sel
  have ds:DifferentiableAt ℝ h x:=by
    rcases Set.mem_insert_iff.mp sel with a|a
    · rw [a];exact gu.congr_of_eventuallyEq up
    · rw [Set.mem_singleton_iff.mp a];exact gl.congr_of_eventuallyEq lo
  have de:DifferentiableAt ℝ (D.nativeCornerSheetEvent h) x:=(differentiableAt_const _).add (D.frame.differentiableAt.comp x (ds.prodMk differentiableAt_id))
  let B:=fun y=>e.symm (D.nativeCornerSheetEvent h y)
  have dir:(B x∈H.Hplus ∧ ∀ᶠ y in 𝓝 x,B y∈H.HplusClosed) ∨ (B x∈H.Hminus ∧ ∀ᶠ y in 𝓝 x,B y∈H.HminusClosed):=by
    rcases Set.mem_insert_iff.mp sel with a|a
    · subst h;exact Or.inl ⟨(sides x wx).1,win.mono fun y hy=>(sides y hy).1.1⟩
    · have a':h=D.lowerSpatialContinuation:=Set.mem_singleton_iff.mp a
      subst h;exact Or.inr ⟨(sides x wx).2,win.mono fun y hy=>(sides y hy).2.1⟩
  have rr:=H.kn_actual_the_original_Faraday_form_on_any_smooth_native_parametrization_of_either_real_ordinary_horizon_sheet_annihilates_all_of_its_tangents_in_any_physical_null_column p (D.nativeCornerSheetEvent h) x (D.nativeSpatialNullAxis h x) de target dual sgn dir (rd.symm ▸ null) v
  rwa [rd] at rr
end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.kn_actual_each_original_sheet_in_one_true_positive_outer_corner_chamber_annihilates_its_own_native_null_axis_in_the_same_physical_Faraday_form_against_all_spatial_parameters
