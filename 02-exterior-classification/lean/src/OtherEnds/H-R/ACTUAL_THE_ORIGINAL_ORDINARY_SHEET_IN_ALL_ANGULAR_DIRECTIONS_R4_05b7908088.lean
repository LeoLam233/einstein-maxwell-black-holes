import TOD6_OTHER_END_ACTUAL_IN_ANY_TRUE_ORDINARY_AFFINE_FOLIATION_CHART_SMOOTH_ON_ONE_FIXED_OPEN_ROOM_ALL_ORIGINAL_SCREEN_METRIC_COEFFICIENTS_ARE_SMOOTH_TO_ALL_ORDERS_ON_ONE_COMMON_ANGULAR_NEIGHBORHOOD_R2
import TOD6_OTHER_END_ACTUAL_THE_SAME_ORDINARY_NULL_FOLIATION_OF_BARE_H_RETURNS_ITS_PHYSICAL_SCREEN_FRAME_AND_ROWS_TOGETHER_WITH_THE_TRUE_NONZERO_NULL_TIME_LINES_AND_FULL_FIXED_OPEN_SMOOTHNESS_R3
import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_TWO_TRANSVERSE_COLUMNS_OF_THE_INVERSE_NATIVE_GENERATOR_CHART_AT_ITS_CENTER_HAVE_EXACTLY_THE_EUCLIDEAN_PHYSICAL_SCREEN_METRIC_NOT_JUST_AN_AUXILIARY_POSITIVE_FORM_R3
import TOD6_OTHER_END_ACTUAL_THE_THREE_ACTUAL_CONTINUOUS_SCREEN_GRAM_ENTRIES_OF_ONE_SMOOTH_NULL_FOLIATION_KEEP_THE_ORIGINAL_BILINEAR_FORM_UNIFORMLY_POSITIVE_IN_ALL_SCREEN_DIRECTIONS_SIMULTANEOUSLY_R3
import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_BARE_ORDINARY_SHEET_IS_LOCALLY_PARAMETRIZED_BY_NONVANISHING_TRUE_NULL_GENERATOR_LINES_AND_TWO_GENUINE_TRANSVERSE_LABELS_WITH_THE_EXACT_ORIGINAL_HORIZON_IMAGE_R4
import TOD6_OTHER_END_ACTUAL_THE_FULL_PHYSICAL_BILINEAR_SCREEN_METRIC_OF_A_GENUINE_THREE_DIMENSIONAL_GENERATOR_CHART_IS_INDEPENDENT_OF_GENERATOR_TIME_BY_SINGLE_RADICAL_DERIVATIVE_AND_REAL_POLARIZATION_R3
import TOD6_OTHER_END_ACTUAL_ANY_TRUE_ORDINARY_NULL_GENERATOR_PARAMETERIZATION_HAS_VANISHING_RADICAL_DERIVATIVE_OF_ITS_OWN_PHYSICAL_SCREEN_METRIC_FROM_THE_ORIGINAL_HORIZON_GEODESICITY_WITHOUT_AN_EXTERNAL_QUOTIENT_ASSUMPTION_R3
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

theorem ClassificationInput.the_original_ordinary_sheet_itself_supplies_the_true_screen_metric_with_uniform_positivity_exact_Euclidean_center_and_invariance_on_every_generator_of_one_open_room
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (ord:p∈H.Hplus):
    ∃ V:Set M,IsOpen V ∧ p∈V ∧ ∃D:H.ActualHorizonGraphBox p V,D.OriginalSmoothPhysicalHorizon ∧
      ∃ (j:ℝ×(ℝ×ℝ)→SpaceTimeModel) (r:ℝ),r>0 ∧ j 0=0 ∧ ContDiffAt ℝ (1+1) j 0 ∧
        let G:=nullFluxBoxMetric (coordTensor H.g p) (extChartAt STModel p p) D.L
        let f:=horizonActualGraphDefining D.b
        (∀ᶠ q in 𝓝 (0:ℝ×(ℝ×ℝ)),f (j q)=0 ∧
          fderiv ℝ j q (1,0)=chartGradient G f (j q) ∧ chartGradient G f (j q)≠0) ∧
        (∀ᶠ y in 𝓝 (0:ℝ×(ℝ×ℝ)),ContDiffAt ℝ ∞ j y) ∧
        (∀ᶠ b in 𝓝 (0:ℝ×ℝ),∀v w:ℝ×ℝ,ContDiffAt ℝ ∞ (fun u:ℝ×ℝ=>immersionMetric G j (0,u) (0,v) (0,w)) b) ∧
        (∀v w:ℝ×ℝ,immersionMetric G j 0 (0,v) (0,w)=v.1*w.1+v.2*w.2) ∧
        (∀ᶠ q in 𝓝 (0:ℝ×(ℝ×ℝ)),∀v:ℝ×ℝ,(v.1^2+v.2^2)/2≤ immersionMetric G j q (0,v) (0,v)) ∧
        ∀b∈ball (0:ℝ×ℝ) r,∀t∈Ioo (-r) r,∀v w:ℝ×ℝ,
          immersionMetric G j (t,b) (0,v) (0,w)=immersionMetric G j (0,b) (0,v) (0,w):=by
  obtain ⟨V,op,mem,D,reg,k,X,Y,W,U,kn,ne,screen,rows,_,uAll,_,u0,wc,uc,_,_,box⟩:=
    H.the_original_ordinary_sheet_has_its_own_true_all_orders_generator_chart_and_keeps_its_normalized_physical_screen_on_those_same_native_transverse_time_lines p ord
  let G:=nullFluxBoxMetric (coordTensor H.g p) (extChartAt STModel p p) D.L
  let f:=horizonActualGraphDefining D.b
  let I:=fun b:ℝ×(ℝ×ℝ)=>(show OriginalGeneratorTubeParameters from (b.1,(b.2,0)))
  let j:=U ∘ I
  have I0:I 0=0:=rfl
  have Ic:ContDiffAt ℝ (1+1) I 0:=contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const)
  have ti:Tendsto I (𝓝 0) (𝓝 0):=I0 ▸ Ic.continuousAt.tendsto
  have jo:j 0=0:=u0
  have jc:ContDiffAt ℝ (1+1) j 0:=(show ContDiffAt ℝ (1+1) U (I 0) from I0.symm ▸ uc).comp 0 Ic
  have tj:Tendsto j (𝓝 0) (𝓝 0):=jo ▸ jc.continuousAt.tendsto
  have jn:=jc.eventually (by decide)
  obtain ⟨_,_,zeroFace⟩:=D.the_true_four_dimensional_height_is_a_regular_defining_function_for_the_physical_horizon_and_its_metric_gradient_is_tangent_along_the_full_germ reg
  have speed:∀ᶠ q in 𝓝 (0:ℝ×(ℝ×ℝ)),f (j q)=0 ∧ fderiv ℝ j q (1,0)=chartGradient G f (j q) ∧ chartGradient G f (j q)≠0:=by
    filter_upwards [ti.eventually box,tj.eventually zeroFace,jn] with q h geom js
    obtain ⟨ne,_,orig⟩:=h.2.2 rfl
    have lin:HasDerivAt (fun t:ℝ=>(t,q.2)) (1,0) q.1:=(hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
    have d:HasDerivAt (fun t:ℝ=>j (t,q.2)) (fderiv ℝ j q (1,0)) q.1:=(js.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt q.1 lin
    exact ⟨geom.1.mp (h.2.1.mpr rfl),d.unique orig,ne⟩
  have rad:=D.the_original_metric_on_any_genuine_generator_foliation_of_this_very_null_sheet_has_zero_radical_derivative_for_every_transverse_quadratic_screen_reading
    reg j (1,0) jo jc (speed.mono fun _ h=>⟨h.1,h.2.1⟩)
  have geo:=tj.eventually (D.the_true_zero_height_germ_itself_owns_its_original_smooth_graph_its_totally_geodesic_tangent_accelerations_and_every_radical_annihilator_needed_for_screen_descent reg)
  obtain ⟨r,hr,persist⟩:=a_native_null_foliation_room_with_zero_radical_derivative_of_its_own_quadratic_metric_has_a_full_common_box_on_which_every_physical_bilinear_screen_reading_is_constant_in_the_generator_time
    G j (by
      filter_upwards [geo,speed,jn,rad] with y shell phase sy h
      obtain ⟨_,_,hg,_,sym,_,_⟩:=shell phase.1
      exact ⟨hg,sy,sym,h⟩)
  have euclid:=D.the_two_transverse_columns_of_the_true_inverse_generator_chart_have_the_exact_original_Euclidean_screen_pairing_at_the_center k X Y ne kn screen W U u0 (wc.differentiableAt (by decide)) (uc.differentiableAt (by decide)) (box.mono fun _ h=>h.1) rows
  let L:(ℝ×(ℝ×ℝ))→L[ℝ]OriginalGeneratorTubeParameters:=(ContinuousLinearMap.fst ℝ _ _).prod ((ContinuousLinearMap.snd ℝ _ _).prod 0)
  have iD:HasFDerivAt I L 0:=L.hasFDerivAt
  have dU:HasFDerivAt U (fderiv ℝ U 0) (I 0):=I0.symm ▸ (uc.differentiableAt (by decide)).hasFDerivAt
  have first:fderiv ℝ j 0=(fderiv ℝ U 0).comp L:=(dU.comp 0 iD).fderiv
  have central(v w:ℝ×ℝ):immersionMetric G j 0 (0,v) (0,w)=v.1*w.1+v.2*w.2:=by
    change chartB G (j 0) (fderiv ℝ j 0 (0,v)) (fderiv ℝ j 0 (0,w))=_
    rw [jo,first]
    exact euclid v w
  have JG:∀ᶠ y in 𝓝 (0:ℝ×(ℝ×ℝ)),MetricJetAt G (j y) ∧ ∀a b,chartB G (j y) a b=chartB G (j y) b a:=by
    filter_upwards [geo,speed] with y cond sp
    obtain ⟨_,_,hg,_,sym,_,_⟩:=cond sp.1
    exact ⟨hg,sym⟩
  have bound:=a_genuinely_normalized_native_two_screen_in_a_true_local_foliation_has_one_uniform_metric_lower_bound_simultaneously_for_all_transverse_vectors G j JG.self_of_nhds.1 jc (JG.mono fun _ h=>h.2) central
  have jAll:∀ᶠ q in 𝓝 (0:ℝ×(ℝ×ℝ)),ContDiffAt ℝ ∞ j q:=by
    filter_upwards [ti.eventually uAll] with q uS
    exact uS.comp q (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const))
  have gamma:=D.the_original_metric_restricted_to_the_genuine_two_angular_columns_of_one_fixed_smooth_foliation_room_is_smooth_to_every_order_on_one_common_open_angular_neighborhood j jo jAll
  exact ⟨V,op,mem,D,reg,j,r,hr,jo,jc,speed,jAll,gamma,central,bound,fun b hb t ht v w=>persist b hb t ht (0,v) (0,w)⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_original_ordinary_sheet_itself_supplies_the_true_screen_metric_with_uniform_positivity_exact_Euclidean_center_and_invariance_on_every_generator_of_one_open_room
