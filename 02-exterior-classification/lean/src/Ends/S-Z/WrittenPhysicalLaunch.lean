import C30RSeatEndsSmoothObserverGerm
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The actual independently chosen intrinsic null marks, normalized with ONE
physical future observer, are smooth as written tangent states on the selected
finite section. The possibly past-pointing native chart velocity does not
need to be chosen to be the original intrinsic mark. -/
theorem the_same_native_section_graph_and_smooth_future_observer_give_the_joint_true_written_position_and_normalized_physical_velocity_of_every_intrinsic_one_sheet_launch
    (H:ClassificationInput (M:=M) (S:=S))(p:M)(ord:p∈H.Hplus)
    (A:OriginalNormalizedSmoothNullLeafRoom H p)(W:(x:M)→TVec x)
    (future:FutureTimelike H.g H.timeDirection p (W p))
    (reg:∀m:M,∀z∈(extChartAt STModel m).target,ContDiffAt ℝ ∞ (writtenTime W m) z)
    (f:(ℝ×ℝ)→ℝ)(f0:f 0=0)(fs:ContDiffAt ℝ ∞ f 0)
    (actual:(ℝ×ℝ)→SpaceTimeModel):
    let E:=OriginalOneSheetWidePlane;let J:=A.actualTimeAngleSweep
    let V:=fun z:E=>velocity (fun t:ℝ=>J (t,z.2)) z.1
    let K:=fun z:E=>(J z,horizonObserverNormalize (H.g (J z)) (V z) (W (J z)))
    let q:=fun y:ℝ×ℝ=>J (f y,y)
    let L:=fun y:ℝ×ℝ=>(q y,horizonObserverNormalize (H.g (q y)) (actual y) (W (q y)))
    (∀ᶠ y:ℝ×ℝ in 𝓝 0, q y∈H.Hplus ∧ FutureTimelike H.g H.timeDirection (q y) (W (q y)) ∧ H.trueOrientedOrdinaryHorizonVelocity (q y) (actual y)) →
    ContDiffAt ℝ ∞ (fun y:ℝ×ℝ=>phaseIn p (L y)) 0 ∧
      (∀ᶠ y:ℝ×ℝ in 𝓝 0,(L y).1∈(extChartAt STModel p).source):=by
  intro E J V K q L data
  let F:=A.trueAffineExtendedRoom
  let lift:=fun e:E=>(e,(0:ℝ))
  let j:=fun e:E=>F (lift e)
  let Z:=fun e:E=>phaseOut p (j e,fderiv ℝ j e (1,0))
  let n:=fun e:E=> -chartB (coordTensor H.g p) (j e) (fderiv ℝ j e (1,0)) (writtenTime W p (j e))
  let chart:=extChartAt STModel p
  have lc:ContDiff ℝ ∞ lift:=contDiff_id.prodMk contDiff_const
  have lt:Tendsto lift (𝓝 (0:E)) (𝓝 0):=lc.continuous.tendsto _
  have form:=lt.eventually A.the_true_ordinary_generator_flow_box_after_inserting_its_original_physical_spacetime_chart_has_bijective_differential_and_all_orders_regularities_throughout_one_genuine_neighborhood
  have js:ContDiffAt ℝ ∞ j 0:=form.self_of_nhds.2.2.1.comp 0 lc.contDiffAt
  have target:j 0∈chart.target:=form.self_of_nhds.1
  have vs:ContDiffAt ℝ ∞ (fun e:E=>fderiv ℝ j e (1,0)) 0:=
    (js.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  have gs:ContDiffAt ℝ ∞ (fun e:E=>chartB (coordTensor H.g p) (j e)) 0:=
    ((actualChartB_smooth H.g H.g_smooth p).contDiffAt ((isOpen_extChartAt_target p).mem_nhds target)).comp 0 js
  have ns:ContDiffAt ℝ ∞ n 0:=((gs.clm_apply vs).clm_apply ((reg p _ target).comp 0 js)).neg
  have native:=A.the_mark_formed_from_the_written_affine_ode_and_the_mark_formed_from_the_velocity_of_the_genuine_fixed_label_physical_curve_are_exactly_the_same_on_one_open_ordinary_room ord
  have metric:∀ᶠ e:E in 𝓝 0,n e= - H.g (J e) (V e) (W (J e)):=by
    filter_upwards [native,form] with e mark sh
    have atP:J e∈chart.source:=sh.2.1
    have writ:phaseIn p (J e,V e)=(j e,fderiv ℝ j e (1,0)):=
      (congrArg (phaseIn p) mark.symm).trans (phaseIn_out p sh.1)
    have col:chartForward p (J e) (V e)=fderiv ℝ j e (1,0):=congrArg Prod.snd writ
    have wt:writtenTime W p (j e)=chartForward p (J e) (W (J e)):=by
      change chartForward p (chart.symm (chart (J e))) (W (chart.symm (chart (J e))))=_
      rw [chart.left_inv atP]
    change -chartB (coordTensor H.g p) (j e) (fderiv ℝ j e (1,0)) (writtenTime W p (j e))=_
    rw [←col,wt,show j e=chart (J e) from rfl,ConverseGlue.actual_coordTensor_bilinear_uses_exact_backward_tangents H.g p (J e) atP,chartBackward_forward p _ atP,chartBackward_forward p _ atP]
  have j0:J 0=p:=A.to_zero
  have timelike:FutureTimelike H.g H.timeDirection (J 0) (W (J 0)):=j0.symm ▸ future
  have no(v:TVec (J 0))(o:H.trueOrientedOrdinaryHorizonVelocity (J 0) v):H.g (J 0) v (W (J 0))≠0:=by
    intro perp
    have nz:v≠0:=by
      intro zero
      have h:=o.2.1
      rw [zero,map_zero,zero_apply] at h
      exact lt_irrefl _ h
    exact (not_le_of_gt timelike.1) (actualLorentz_causalPerp_nonnegative H.g H.lorentz (J 0) v (W (J 0)) nz o.1.le perp)
  have nn:n 0≠0:=by
    rw [metric.self_of_nhds,neg_ne_zero]
    rcases A.at_every_point_of_the_same_true_ordinary_open_native_sheet_its_actual_clock_velocity_supplies_the_oriented_horizon_mark_in_one_of_the_two_physical_directions.self_of_nhds with yes|no'
    · exact no _ yes
    · intro q
      apply no (-(V 0)) no'
      rw [map_neg,neg_apply,q,neg_zero]
  have labels:∀ᶠ e:E in 𝓝 0,phaseScale (n e)⁻¹ (Z e)=K e:=by
    filter_upwards [metric,native] with e m shape
    change phaseScale (n e)⁻¹ (phaseOut p (j e,fderiv ℝ j e (1,0)))=_
    rw [m,shape]
    apply Prod.ext
    · rfl
    change (-H.g (J e) (V e) (W (J e)))⁻¹ • V e=(((-1:ℝ)/H.g (J e) (V e) (W (J e))) • V e)
    rw [inv_neg,neg_div,one_div]

  let b:=fun y:ℝ×ℝ=>(f y,y)
  have bc:ContDiffAt ℝ ∞ b 0:=fs.prodMk contDiffAt_id
  have bz:b 0=(0:E):=Prod.ext f0 rfl
  have bt:Tendsto b (𝓝 0) (𝓝 (0:E)):=bz ▸ bc.continuousAt.tendsto
  have norms:∀ᶠ y:ℝ×ℝ in 𝓝 0,K (b y)=L y:=by
    have vel:=A.at_every_point_of_the_same_true_ordinary_open_native_sheet_its_actual_clock_velocity_supplies_the_oriented_horizon_mark_in_one_of_the_two_physical_directions
    filter_upwards [data,bt.eventually vel] with y present oriented
    exact Prod.ext rfl (H.normalizing_either_native_clock_direction_of_a_genuine_ordinary_ray_by_any_future_observer_gives_a_positive_multiple_of_every_intrinsic_future_mark_and_the_same_original_affine_relation (q y) present.1 (actual y) (V (b y)) (W (q y)) present.2.2 oriented present.2.1).2.2.1
  let B:=fun z:E=>(j z,(n z)⁻¹ • fderiv ℝ j z (1,0))
  have bs:ContDiffAt ℝ ∞ B 0:=js.prodMk ((ns.inv nn).smul vs)
  have seed:∀ᶠ z:E in 𝓝 0,phaseIn p (K z)=B z:=by
    filter_upwards [form,labels] with z good eq
    rw [←eq]
    have pow:=phaseIn_out p (z:=(j z,fderiv ℝ j z (1,0))) good.1
    change phaseIn p (phaseScale (n z)⁻¹ (phaseOut p (j z,fderiv ℝ j z (1,0))))=_
    have scaled(t:ℝ)(w:M×SpaceTimeModel):phaseIn p (phaseScale t w)=((phaseIn p w).1,t • (phaseIn p w).2):=by
      rcases w with ⟨m,v⟩
      exact Prod.ext rfl ((chartForward p m).map_smul t v)
    rw [scaled,pow]
  refine ⟨((show ContDiffAt ℝ ∞ B (b 0) from bz.symm ▸ bs).comp 0 bc).congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [bt.eventually seed,norms] with y h z
    rw [←z];exact h
  · filter_upwards [bt.eventually form] with y hy;exact hy.2.1
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_native_section_graph_and_smooth_future_observer_give_the_joint_true_written_position_and_normalized_physical_velocity_of_every_intrinsic_one_sheet_launch
