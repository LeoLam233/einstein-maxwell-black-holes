import TOD6_OTHER_END_ACTUAL_EVERY_NATIVE_IMMERSION_INTO_THE_ACTUAL_SPACETIME_HAS_EXACTLY_ITS_OWN_PHYSICAL_METRIC_IN_THE_ORIGINAL_NULL_GRAPH_BOX_COORDINATES_FOR_ALL_SOURCE_DIRECTIONS_R2
import TOD6_OTHER_END_ACTUAL_EVERY_TRUE_CHOICE_OF_NATIVE_NULL_CLOCK_ON_THE_SAME_ORIGINAL_SMOOTH_HORIZON_DESCENDS_ITS_METRIC_TO_THE_SCREEN_WITHOUT_FIXING_THE_GENERATOR_SPEED
import TOD6_OTHER_END_ACTUAL_THE_FULL_PHYSICAL_BILINEAR_SCREEN_METRIC_OF_A_GENUINE_THREE_DIMENSIONAL_GENERATOR_CHART_IS_INDEPENDENT_OF_GENERATOR_TIME_BY_SINGLE_RADICAL_DERIVATIVE_AND_REAL_POLARIZATION_R3
import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_ORDINARY_SHEET_HAS_A_SINGLE_GENUINE_SMOOTH_TWO_SCREEN_METRIC_AGREEING_WITH_EVERY_ORIGINAL_GENERATOR_TIME_READING_AND_UNIFORMLY_POSITIVE_IN_ALL_ANGULAR_DIRECTIONS_R4
import TOD6_OTHER_END_ACTUAL_THE_PHYSICAL_DEFINING_HEIGHT_AND_ITS_TRUE_RADICAL_ON_AN_ORIGINAL_ORDINARY_SHEET_HAVE_THE_FULL_SMOOTH_GERM_OF_THE_ORIGINAL_INPUT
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

theorem ClassificationInput.every_actual_spacetime_parametrization_of_the_ordinary_horizon_by_null_clock_curves_has_a_full_open_box_on_which_its_physical_metric_descends_to_the_two_angles_independently_of_the_native_clock
    (H:ClassificationInput (M:=M) (S:=S)) (B:ℝ×(ℝ×ℝ)→M)
    (ordinary:B 0∈H.Hplus) (reg:∀ᶠ x in 𝓝 (0:ℝ×(ℝ×ℝ)),ContMDiffAt 𝓘(ℝ,ℝ×(ℝ×ℝ)) STModel (1+1) B x)
    (face:∀ᶠ y in 𝓝 (0:ℝ×(ℝ×ℝ)),B y∈H.HplusClosed ∧ let L:=mfderiv 𝓘(ℝ,ℝ×(ℝ×ℝ)) STModel B y
      H.g (B y) (L (1,0)) (L (1,0))=0):
    let γ:=fun y:ℝ×(ℝ×ℝ)=>fun u v:ℝ×(ℝ×ℝ)=>H.g (B y) (mfderiv 𝓘(ℝ,ℝ×(ℝ×ℝ)) STModel B y u) (mfderiv 𝓘(ℝ,ℝ×(ℝ×ℝ)) STModel B y v)
    ∃r>0,∀b∈ball (0:ℝ×ℝ) r,∀t∈Ioo (-r) r,
      (∀u:ℝ×(ℝ×ℝ),γ (t,b) (1,0) u=0) ∧ ∀u v:ℝ×(ℝ×ℝ),γ (t,b) u v=γ (0,b) u v:=by
  let E:=ℝ×(ℝ×ℝ)
  let p:=B 0
  let I:=𝓘(ℝ,E)
  obtain ⟨V,_,_,D,rig,_⟩:=H.the_original_ordinary_sheet_itself_supplies_the_true_screen_metric_with_uniform_positivity_exact_Euclidean_center_and_invariance_on_every_generator_of_one_open_room p ordinary
  let e:=extChartAt STModel p
  let G:=nullFluxBoxMetric (coordTensor H.g p) (e p) D.L
  let f:=horizonActualGraphDefining D.b
  let j:=fun y:E=>D.L.symm (e (B y)-e p)
  let γ:=fun y:E=>fun u v:E=>H.g (B y) (mfderiv I STModel B y u) (mfderiv I STModel B y v)
  have ps:p∈(extChartAt STModel p).source:=mem_extChartAt_source p
  have einf:ContMDiffAt STModel STModel ∞ e p:=contMDiffAt_extChartAt' (I:=STModel) (x:=p) (by simpa only [extChartAt_source] using ps)
  have e0:ContMDiffAt STModel STModel (1+1) e p:=einf.of_le (by simp)
  have chart0:ContDiffAt ℝ (1+1) (e ∘ B) 0:=contMDiffAt_iff_contDiffAt.mp (e0.comp 0 reg.self_of_nhds)
  have j0:j 0=0:=by change D.L.symm (e p-e p)=0;rw [sub_self,map_zero]
  have jc:ContDiffAt ℝ (1+1) j 0:=D.L.symm.contDiff.contDiffAt.comp 0 (chart0.sub contDiffAt_const)
  have jt:Tendsto j (𝓝 0) (𝓝 0):=j0 ▸ jc.continuousAt.tendsto
  have ere:∀ᶠ y in 𝓝 (0:E),B y∈e.source:=reg.self_of_nhds.continuousAt.eventually ((isOpen_extChartAt_source p).mem_nhds ps)
  have rr:∀ᶠ y in 𝓝 (0:E),ContMDiffAt I STModel (1+1) B y:=reg
  have equal:∀ᶠ y in 𝓝 (0:E),∀u v:E,immersionMetric G j y u v=γ y u v:=by
    filter_upwards [ere,rr] with y ey ry
    exact D.the_native_graph_box_reading_of_any_real_spacetime_section_has_exactly_its_physical_metric_in_all_tangent_slots B y (ry.mdifferentiableAt (by decide)) ey
  have height:=jt.eventually (D.the_true_four_dimensional_height_is_a_regular_defining_function_for_the_physical_horizon_and_its_metric_gradient_is_tangent_along_the_full_germ_at_full_original_smoothness rig).2.2
  have own:∀ᶠ y in 𝓝 (0:E),f (j y)=0 ∧ chartB G (j y) (fderiv ℝ j y (1,0)) (fderiv ℝ j y (1,0))=0:=by
    filter_upwards [ere,height,face,equal] with y ey hy yy eq
    have ev:e p+D.L (j y)=e (B y):=by change e p+D.L (D.L.symm (e (B y)-e p))=_;rw [D.L.apply_symm_apply];abel
    have recovered:e.symm (e p+D.L (j y))=B y:=by rw [ev];exact e.left_inv ey
    exact ⟨hy.1.mp (show e.symm (e p+D.L (j y))∈H.HplusClosed by rw [recovered];exact yy.1),(eq (1,0) (1,0)).trans yy.2⟩
  obtain ⟨rad,transport⟩:=D.in_every_actual_C2_clock_chart_on_the_same_original_null_sheet_a_pointwise_null_time_column_annihilates_all_true_tangents_and_transports_every_screen_reading_regardless_of_its_speed rig j (1,0) j0 jc own
  have geo:=jt.eventually (D.the_true_zero_height_germ_itself_owns_its_original_smooth_graph_its_totally_geodesic_tangent_accelerations_and_every_radical_annihilator_needed_for_screen_descent rig)
  have metric:∀ᶠ y in 𝓝 (0:E),MetricJetAt G (j y) ∧ ContDiffAt ℝ (1+1) j y ∧ (∀u v,chartB G (j y) u v=chartB G (j y) v u) ∧
      ∀v:E,fderiv ℝ (fun z:E=>immersionMetric G j z v v) y (1,0)=0:=by
    filter_upwards [geo,own,jc.eventually (by decide),transport] with y g oy js tr
    obtain ⟨_,_,hs,_,sym,_,_⟩:=g oy.1
    exact ⟨hs,js,sym,tr⟩
  obtain ⟨r,hr,reads⟩:=a_native_null_foliation_room_with_zero_radical_derivative_of_its_own_quadratic_metric_has_a_full_common_box_on_which_every_physical_bilinear_screen_reading_is_constant_in_the_generator_time G j metric
  obtain ⟨a,ha,uniform⟩:=Metric.nhds_basis_ball.mem_iff.mp (equal.and rad)
  let d:=min r a
  have dp:0<d:=lt_min hr ha
  have inside{t:ℝ}{b:ℝ×ℝ}(tb:t∈Ioo (-d) d)(bb:b∈ball (0:ℝ×ℝ) d):(t,b)∈ball (0:E) a:=by
    change max (dist t 0) (dist b 0)<a
    have dt:dist t 0<d:=by rwa [Real.dist_eq,sub_zero,abs_lt]
    exact (max_lt_iff.mpr ⟨dt,bb⟩).trans_le (min_le_right r a)
  refine ⟨d,dp,?_⟩
  intro b hb t ht
  obtain ⟨eq,radical⟩:=uniform (inside ht hb)
  have zt:(0:ℝ)∈Ioo (-d) d:=⟨neg_lt_zero.mpr dp,dp⟩
  have eq0:∀u v:E,immersionMetric G j (0,b) u v=γ (0,b) u v:=(uniform (inside zt hb)).1
  have rb:b∈ball (0:ℝ×ℝ) r:=(show dist b 0<d from hb).trans_le (min_le_left r a)
  have rt:t∈Ioo (-r) r:=⟨(neg_le_neg (min_le_left r a)).trans_lt ht.1,ht.2.trans_le (min_le_left r a)⟩
  exact ⟨fun v=>(eq (1,0) v).symm.trans (radical v),fun u v=>(eq u v).symm.trans ((reads b rb t rt u v).trans (eq0 u v))⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.every_actual_spacetime_parametrization_of_the_ordinary_horizon_by_null_clock_curves_has_a_full_open_box_on_which_its_physical_metric_descends_to_the_two_angles_independently_of_the_native_clock
