import TOD6_OTHER_END_ACTUAL_ON_EVERY_GENUINE_ORDINARY_SPACETIME_SHEET_THE_QUADRATIC_PHYSICAL_SCREEN_METRIC_OF_ANY_NATIVE_PARAMETER_SPACE_HAS_ZERO_DERIVATIVE_IN_AN_ARBITRARY_ACTUAL_NULL_COLUMN
import TOD6_OTHER_END_ACTUAL_ON_THE_WHOLE_ACTUAL_SMOOTH_HORIZON_GRAPH_NEAR_A_VISIBLE_ORIGINAL_EVENT_EVERY_NATIVE_NULL_TANGENT_IS_A_MULTIPLE_OF_THE_TRUE_METRIC_GRADIENT_OF_ITS_OWN_DEFINING_HEIGHT
import TOD6_HORIZON_ACTUAL_OLD_GRAPH_REPARAMETERIZATION_GERM
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem ClassificationInput.kn_actual_every_smooth_parametrization_of_the_real_ordinary_future_sheet_reads_its_two_original_Maxwell_contractions_as_zero_against_any_single_null_column_without_a_separate_screen_or_an_input_Ricci_row
    (H:ClassificationInput (M:=M) (S:=S)) (B:E→M) (x w:E) (ordinary:B x∈H.Hplus)
    (reg:MDifferentiableAt 𝓘(ℝ,E) STModel B x) (face:∀ᶠ y in 𝓝 x,B y∈H.HplusClosed):
    let p:=B x
    let L:=mfderiv 𝓘(ℝ,E) STModel B x
    H.g p (L w) (L w)=0 → ∀v:E,
      H.F p (L w) (L v)=0 ∧
      actualOrientedDual (horizon_local_chart_orientation p) H.g H.F p (L w) (L v)=0:=by
  intro p L n
  obtain ⟨V,_,_,D,rig,_⟩:=H.the_original_ordinary_sheet_itself_supplies_the_true_screen_metric_with_uniform_positivity_exact_Euclidean_center_and_invariance_on_every_generator_of_one_open_room p ordinary
  let e:=extChartAt STModel p
  let z:=e p
  let J:=fluxBoxFrame 1 (by norm_num)
  let Y:=fun y:SpaceModel=>J (D.b y,y)
  let G:=nullFluxBoxMetric (coordTensor H.g p) z D.L
  let f:=horizonActualGraphDefining D.b
  let j:=fun y:E=>D.L.symm (e (B y)-z)
  let π:=nullAreaGraphProjection
  let P:=π∘j
  have ep:p∈e.source:=mem_extChartAt_source p
  have de:MDifferentiableAt STModel STModel e p:=mdifferentiableAt_extChartAt (I:=STModel) (x:=p) (by simpa only [e,extChartAt_source] using ep)
  have ds:DifferentiableAt ℝ (e ∘ B) x:=mdifferentiableAt_iff_differentiableAt.mp (de.comp x reg)
  have dj:HasFDerivAt j (D.L.symm.toContinuousLinearMap.comp (fderiv ℝ (e∘B) x)) x:=D.L.symm.toContinuousLinearMap.hasFDerivAt.comp x (ds.hasFDerivAt.sub_const z)
  have j0:j x=0:=by change D.L.symm (z-z)=0;rw [sub_self,map_zero]
  have p0:P x=0:=by change π (j x)=0;rw [j0,map_zero]
  have y0:Y 0=0:=by change J (D.b 0,0)=0;rw [D.center];exact J.map_zero
  have jt:Tendsto j (𝓝 x) (𝓝 0):=j0 ▸ dj.continuousAt.tendsto
  have back:∀ᶠ y in 𝓝 x,B y∈e.source:=reg.continuousAt.eventually ((isOpen_extChartAt_source p).mem_nhds ep)
  have Hf:=D.the_true_four_dimensional_height_is_a_regular_defining_function_for_the_physical_horizon_and_its_metric_gradient_is_tangent_along_the_full_germ_at_full_original_smoothness rig
  have height:(f∘j)=ᶠ[𝓝 x] fun _=>0:=by
    filter_upwards [back,face,jt.eventually Hf.2.2] with y hy hf he
    have ev:e p+D.L (j y)=e (B y):=by change z+D.L (D.L.symm (e (B y)-z))=_;rw [D.L.apply_symm_apply];abel
    exact he.1.mp (by rw [ev,e.left_inv hy];exact hf)
  have slope:fderiv ℝ f 0 (fderiv ℝ j x w)=0:=by
    have ff:DifferentiableAt ℝ f (j x):=j0.symm ▸ Hf.2.1.differentiableAt (by simp)
    have eq:fderiv ℝ (f∘j) x=fderiv ℝ (fun _:E=>(0:ℝ)) x:=height.fderiv_eq
    rw [fderiv_comp x ff dj.differentiableAt,show fderiv ℝ (fun _:E=>(0:ℝ)) x=0 from (hasFDerivAt_const (0:ℝ) x).fderiv,j0] at eq
    exact congrArg (fun a:E→L[ℝ]ℝ=>a w) eq
  have metric:=D.the_native_graph_box_reading_of_any_real_spacetime_section_has_exactly_its_physical_metric_in_all_tangent_slots B x reg ep w w
  change chartB G (j x) (fderiv ℝ j x w) (fderiv ℝ j x w)=_ at metric
  rw [j0] at metric
  have prop:=D.every_null_tangent_to_the_actual_original_graph_is_pointwise_a_multiple_of_its_native_metric_gradient_on_one_open_sheet_patch rig
  have prop0:=prop.self_of_nhds (fderiv ℝ j x w)
  change (fderiv ℝ f (Y 0) _) =0 → chartB G (Y 0) _ _=0 → _ at prop0
  rw [y0] at prop0
  obtain ⟨a,aa⟩:=prop0 slope (metric.trans n)
  obtain ⟨r,pr,db,rows⟩:=rig
  have at0:((0:SpaceModel)∈ball 0 r):=mem_ball_self pr
  have yr:DifferentiableAt ℝ Y 0:=J.differentiableAt.comp 0 (((db.contDiffAt (isOpen_ball.mem_nhds at0)).differentiableAt (by simp)).prodMk differentiableAt_id)
  have re:j=ᶠ[𝓝 x](Y∘P):=height.mono fun y hy=>horizon_actual_old_defining_zero_reads_same_immersion D.b (j y) hy
  have ps:DifferentiableAt ℝ P x:=π.differentiableAt.comp x dj.differentiableAt
  have eq:fderiv ℝ j x=fderiv ℝ (Y∘P) x:=re.fderiv_eq
  rw [fderiv_comp x (p0.symm ▸ yr) ps,p0] at eq
  have vv(u:E):fderiv ℝ j x u=fderiv ℝ Y 0 (fderiv ℝ P x u):=congrArg (fun A:E→L[ℝ]SpaceTimeModel=>A u) eq
  have line(u:E):D.L (fderiv ℝ j x u)=chartForward p p (L u):=by
    rw [dj.fderiv,ContinuousLinearMap.comp_apply]
    change D.L (D.L.symm (((fderiv ℝ (e∘B) x) u)))=_
    rw [D.L.apply_symm_apply]
    rw [←mfderiv_eq_fderiv,mfderiv_comp x de reg];rfl
  have physical(F:MetricField M) (u v:E):
      F p (L u) (L v)=chartB (coordTensor F p) z (D.L (fderiv ℝ j x u)) (D.L (fderiv ℝ j x v)):=by
    rw [line,line,chartB_read_at_source F p p ep,chartBackward_forward p p ep,chartBackward_forward p p ep]
  let k:=chartGradient G f 0
  have aa':fderiv ℝ j x w=a • k:=by
    change fderiv ℝ j x w=a • chartGradient G f (Y 0) at aa
    simpa only [y0] using aa
  have rr:=rows 0 at0
  change _ ∧ _ ∧ (∀u:SpaceModel,chartB (coordTensor H.F p) (z+D.L (Y 0)) (D.L (chartGradient G f (Y 0))) (D.L (fderiv ℝ Y 0 u))=0) ∧
    ∀u:SpaceModel,chartB (coordTensor (actualOrientedDual (horizon_local_chart_orientation p) H.g H.F) p) (z+D.L (Y 0)) (D.L (chartGradient G f (Y 0))) (D.L (fderiv ℝ Y 0 u))=0 at rr
  rw [y0,map_zero,add_zero] at rr
  intro v
  constructor
  · rw [physical H.F,aa',vv v,map_smul,map_smul,_root_.smul_apply,rr.2.2.1 (fderiv ℝ P x v),smul_zero]
  · rw [physical (actualOrientedDual _ _ _),aa',vv v,map_smul,map_smul,_root_.smul_apply,rr.2.2.2 (fderiv ℝ P x v),smul_zero]
end
end EMClassification
#print axioms EMClassification.ClassificationInput.kn_actual_every_smooth_parametrization_of_the_real_ordinary_future_sheet_reads_its_two_original_Maxwell_contractions_as_zero_against_any_single_null_column_without_a_separate_screen_or_an_input_Ricci_row
