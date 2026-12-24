import C30RSeatEndsTheOriginalStationaryAffineRecutOfTheSameOrdinaryEdgeInItsOwnObserverGaugeHasExactlyTheDifferenceOfItsTwoPhysicalAngularConnectionReadingsAsTheLocalLogarithmicGainR5
import C30RSeatEndsSmoothObserverGerm
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open ClassificationInput
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- The field being differentiated is the genuine mark normalized by the
single previously chosen physical observer (even for a past-pointing native
time). No regularity is required of the arbitrary original intrinsic marked
generator. The same written section and phase are retained to determine the
transformation on EVERY overlap of source charts. -/
theorem the_same_original_observer_on_a_genuine_ordinary_screen_pays_the_written_physical_section_and_radical_and_the_covariant_logarithmic_differential_of_the_exact_stationary_recut
    (H:ClassificationInput (M:=M) (S:=S))(C:Set M)(p:M)(cp:p∈C)(ord:p∈H.Hplus)
    (W:(x:M)→TVec x)(future:∀x∈C,FutureTimelike H.g H.timeDirection x (W x))
    (wreg:∀m:M,∀z∈(extChartAt STModel m).target,ContDiffAt ℝ ∞ (writtenTime W m) z)
    (A:OriginalNormalizedSmoothNullLeafRoom H p)(f:(ℝ×ℝ)→ℝ)(f0:f 0=0)(fs:ContDiffAt ℝ ∞ f 0)
    (k:(ℝ×ℝ)→SpaceTimeModel):
    let Y:=ℝ×ℝ;let E:=OriginalOneSheetWidePlane;let J:=A.actualTimeAngleSweep
    let q:=fun y:Y=>J (f y,y)
    let L:=fun y:Y=>(q y,horizonObserverNormalize (H.g (q y)) (k y) (W (q y)))
    let P:=fun a:E=>(A.read (H.flow.eval a.1 (J (0,a.2)))).2.1
    (∀ᶠ y:Y in 𝓝 0,q y∈C ∧ q y∈H.Hplus ∧ H.trueOrientedOrdinaryHorizonVelocity (q y) (k y))→
    ∃(j' k':Y→SpaceTimeModel)(η:Y→Y→L[ℝ]ℝ)(τ a:E→ℝ),
       (∀ᶠ y:Y in 𝓝 0,j' y∈(extChartAt STModel p).target ∧ phaseOut p (j' y,k' y)=L y ∧
        DifferentiableAt ℝ j' y ∧ DifferentiableAt ℝ k' y ∧ k' y≠0 ∧
        ∀v:Y,normCutPullNabla (coordTensor H.g p) j' k' y v=η y v • k' y) ∧
       ∀ᶠ z:E in 𝓝 0,0<a z ∧ ActualAffineRead H (H.stationaryPhase z.1 (L z.2)) (L (P z)) (τ z,a z) ∧
         HasFDerivAt (fun y:Y=>Real.log (a (z.1,y)))
           (η z.2-(η (P z)).comp (fderiv ℝ (fun y:Y=>P (z.1,y)) z.2)) z.2:=by
  classical
  intro Y E J q L₀ P orig
  let Jv:=fun z:E=>velocity (fun t:ℝ=>J (t,z.2)) z.1
  let K:=fun z:E=>(J z,horizonObserverNormalize (H.g (J z)) (Jv z) (W (J z)))
  let F:=A.trueAffineExtendedRoom
  let L:=fun e:E=>(e,(0:ℝ))
  let j:=fun e:E=>F (L e)
  let Z:=fun e:E=>phaseOut p (j e,fderiv ℝ j e (1,0))
  let n:=fun e:E=> -chartB (coordTensor H.g p) (j e) (fderiv ℝ j e (1,0)) (writtenTime W p (j e))
  let chart:=extChartAt STModel p
  have lc:ContDiff ℝ ∞ L:=contDiff_id.prodMk contDiff_const
  have lt:Tendsto L (𝓝 (0:E)) (𝓝 0):=lc.continuous.tendsto _
  have form:=lt.eventually A.the_true_ordinary_generator_flow_box_after_inserting_its_original_physical_spacetime_chart_has_bijective_differential_and_all_orders_regularities_throughout_one_genuine_neighborhood
  have js:ContDiffAt ℝ ∞ j 0:=form.self_of_nhds.2.2.1.comp 0 lc.contDiffAt
  have target:j 0∈chart.target:=form.self_of_nhds.1
  have vs:ContDiffAt ℝ ∞ (fun e:E=>fderiv ℝ j e (1,0)) 0:=
    (js.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  have gs:ContDiffAt ℝ ∞ (fun e:E=>chartB (coordTensor H.g p) (j e)) 0:=
    ((actualChartB_smooth H.g H.g_smooth p).contDiffAt ((isOpen_extChartAt_target p).mem_nhds target)).comp 0 js
  have ns:ContDiffAt ℝ ∞ n 0:=((gs.clm_apply vs).clm_apply ((wreg p _ target).comp 0 js)).neg
  have native:=A.the_mark_formed_from_the_written_affine_ode_and_the_mark_formed_from_the_velocity_of_the_genuine_fixed_label_physical_curve_are_exactly_the_same_on_one_open_ordinary_room ord
  have metric:∀ᶠ e:E in 𝓝 0,n e= - H.g (J e) (Jv e) (W (J e)):=by
    filter_upwards [native,form] with e mark sh
    have atP:J e∈chart.source:=sh.2.1
    have writ:phaseIn p (J e,Jv e)=(j e,fderiv ℝ j e (1,0)):=
      (congrArg (phaseIn p) mark.symm).trans (phaseIn_out p sh.1)
    have col:chartForward p (J e) (Jv e)=fderiv ℝ j e (1,0):=congrArg Prod.snd writ
    have wt:writtenTime W p (j e)=chartForward p (J e) (W (J e)):=by
      change chartForward p (chart.symm (chart (J e))) (W (chart.symm (chart (J e))))=_
      rw [chart.left_inv atP]
    change -chartB (coordTensor H.g p) (j e) (fderiv ℝ j e (1,0)) (writtenTime W p (j e))=_
    rw [←col,wt,show j e=chart (J e) from rfl,ConverseGlue.actual_coordTensor_bilinear_uses_exact_backward_tangents H.g p (J e) atP,chartBackward_forward p _ atP,chartBackward_forward p _ atP]
  have j0:J 0=p:=A.to_zero
  have timelike:FutureTimelike H.g H.timeDirection (J 0) (W (J 0)):=j0.symm ▸ future p cp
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
      apply no (-(Jv 0)) no'
      rw [map_neg,neg_apply,q,neg_zero]
  have labels:∀ᶠ e:E in 𝓝 0,phaseScale (n e)⁻¹ (Z e)=K e:=by
    filter_upwards [metric,native] with e m shape
    change phaseScale (n e)⁻¹ (phaseOut p (j e,fderiv ℝ j e (1,0)))=_
    rw [m,shape]
    apply Prod.ext
    · rfl
    change (-H.g (J e) (Jv e) (W (J e)))⁻¹ • Jv e=(((-1:ℝ)/H.g (J e) (Jv e) (W (J e))) • Jv e)
    rw [inv_neg,neg_div,one_div]

  let ins:=fun y:Y=>(f y,y)
  have iz:ins 0=0:=Prod.ext f0 rfl
  have it:Tendsto ins (𝓝 (0:Y)) (𝓝 (0:E)):=iz ▸ (fs.continuousAt.prodMk continuousAt_id).tendsto
  have is₁:ContDiffAt ℝ ∞ ins 0:=fs.prodMk contDiffAt_id
  let j':=j∘ins
  let k':=fun y:Y=>(n (ins y))⁻¹ • (fderiv ℝ j (ins y) ((1:ℝ),(0:Y)))
  let mark:=fun y:Y=>phaseScale (n (ins y))⁻¹ (Z (ins y))
  have aj:ContDiffAt ℝ ∞ j' 0:=(iz.symm ▸ js).comp 0 is₁
  have ak:ContDiffAt ℝ ∞ k' 0:=((iz.symm ▸ (ns.inv nn)).comp 0 is₁).smul ((iz.symm ▸ vs).comp 0 is₁)
  have dj:∀ᶠ y:Y in 𝓝 0,DifferentiableAt ℝ j' y:=((aj.of_le (show (1:WithTop ENat)≤∞ by simp)).eventually (by decide)).mono (fun _ v=>v.differentiableAt (by simp))
  have dk:∀ᶠ y:Y in 𝓝 0,DifferentiableAt ℝ k' y:=((ak.of_le (show (1:WithTop ENat)≤∞ by simp)).eventually (by decide)).mono (fun _ v=>v.differentiableAt (by simp))
  have eq:∀ᶠ y:Y in 𝓝 0,mark y=L₀ y:=by
    filter_upwards [it.eventually labels,it.eventually A.at_every_point_of_the_same_true_ordinary_open_native_sheet_its_actual_clock_velocity_supplies_the_oriented_horizon_mark_in_one_of_the_two_physical_directions,orig] with y m axis t
    exact m.trans (Prod.ext rfl (H.normalizing_either_native_clock_direction_of_a_genuine_ordinary_ray_by_any_future_observer_gives_a_positive_multiple_of_every_intrinsic_future_mark_and_the_same_original_affine_relation (q y) t.2.1 (k y) (Jv (ins y)) (W (q y)) t.2.2 axis (future _ t.1)).2.2.1)
  have expressed(y:Y):phaseOut p (j' y,k' y)=mark y:=by
    apply Prod.ext
    · rfl
    change chartBackward p _ ((n (ins y))⁻¹ • _)=(n (ins y))⁻¹ • chartBackward p _ _
    rw [map_smul]
  obtain ⟨η,τ,a,connection,gain⟩:=
    the_genuine_local_stationary_affine_recut_in_an_original_normalized_ordinary_horizon_chart_has_the_exact_covariant_log_speed_law_for_its_own_observer_mark H p ord A f f0 fs n nn ns
  have ft:∀ᶠ y:Y in 𝓝 0,j' y∈(extChartAt STModel p).target:=it.eventually (form.mono (fun _ v=>v.1))
  obtain ⟨pr,pid,_,_⟩:=A.the_jointly_smooth_native_ordinary_screen_motion_satisfies_the_original_Killing_group_law_as_a_single_germ_in_two_times_and_the_angle_even_though_its_section_may_move
  have p0:P (0:E)=0:=pid.self_of_nhds
  have pt:Tendsto P (𝓝 (0:E)) (𝓝 (0:Y)):=p0 ▸ pr.self_of_nhds.continuousAt.tendsto
  refine ⟨j',k',η,τ,a,?_,?_⟩
  · filter_upwards [ft,eq,dj,dk,connection] with y fit equal fD kD paid
    exact ⟨fit,(expressed y).trans equal,fD,kD,paid⟩
  · filter_upwards [gain,(continuous_snd.tendsto (0:E)).eventually eq,pt.eventually eq] with z row src dst
    refine ⟨row.1,?_,row.2.2⟩
    change ActualAffineRead H (H.stationaryPhase z.1 (L₀ z.2)) (L₀ (P z)) _
    rw [←src,←dst];exact row.2.1
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_original_observer_on_a_genuine_ordinary_screen_pays_the_written_physical_section_and_radical_and_the_covariant_logarithmic_differential_of_the_exact_stationary_recut
