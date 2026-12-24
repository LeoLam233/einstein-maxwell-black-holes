import TOD6_OTHER_END_ACTUAL_C30R_GENUINE_ORDINARY_RECUT_NORMALIZATION_FOR_BOTH_DIRECTIONS_OF_THE_SAME_NATIVE_CLOCK_R3

import TOD6_OTHER_END_ACTUAL_C30R_A_SMOOTH_NATIVE_EDGE_GRAPH_ON_THE_ACTUAL_COMPACT_ORDINARY_HORIZON_PAYS_THE_TRUE_WRITTEN_NULL_GENERATOR_SEED_AND_ITS_TIME_ORIENTATION_ON_THE_FULL_GRAPH_GERM_R5

import TOD6_OTHER_END_ACTUAL_C30R_RESCALE_THE_TRUE_ORDINARY_HORIZON_ARC_ITSELF_TO_ANY_POSITIVE_PHYSICAL_SPEED_AND_NORMALIZE_IT_WITH_A_SMOOTH_FUTURE_OBSERVER_ON_THE_ACTUAL_COMPACT_EDGE_R6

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

namespace ClassificationInput
theorem the_actual_smooth_observer_on_the_entire_compact_physical_edge_supplies_the_genuine_smooth_affine_stationary_recut_in_every_ordinary_chart_even_if_the_other_labels_are_bifurcating
    (H:ClassificationInput (M:=M) (S:=S))(C:Set M)(cc:IsCompact C):
    ∃W:(x:M)→TVec x,(∀x∈C,FutureTimelike H.g H.timeDirection x (W x)) ∧
      (∀m:M,∀z∈(extChartAt STModel m).target,ContDiffAt ℝ ∞ (writtenTime W m) z) ∧
      ∀p∈C,p∈H.Hplus→∀A:OriginalNormalizedSmoothNullLeafRoom H p,
      let E:=OriginalOneSheetWidePlane;let J:=A.actualTimeAngleSweep
      let V:=fun z:E=>velocity (fun t:ℝ=>J (t,z.2)) z.1
      let K:=fun z:E=>(J z,horizonObserverNormalize (H.g (J z)) (V z) (W (J z)))
      let P:=fun e:E=>(A.read (H.flow.eval e.1 (J (0,e.2)))).2.1
      ∀f:(ℝ×ℝ)→ℝ,f 0=0→ContDiffAt ℝ ∞ f 0→
        let launch:=fun e:E=>H.stationaryPhase e.1 (K (f e.2,e.2))
        let recut:=fun e:E=>K (f (P e),P e)
        ∃τ d:E→ℝ,ContDiffAt ℝ ∞ τ 0 ∧ ContDiffAt ℝ ∞ d 0 ∧
          ∀ᶠ e:E in 𝓝 0,0<d e ∧ τ e∈H.originalCenteredAffineDomain (launch e) ∧
            H.originalCenteredAffinePhase (launch e) (τ e)=phaseScale (d e) (recut e):=by
  obtain ⟨W,future,reg⟩:=H.horizon_generator_smooth_actual_observer_on_compact cc
  refine ⟨W,future,reg,?_⟩
  intro p cp ord A E J V K P f f0 fs launch recut
  let D:=E×ℝ;let X:=D×ℝ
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
  obtain ⟨gt,gg,st,sg,land⟩:=A.the_original_written_null_flow_between_arbitrary_nearby_ordinary_cuts_has_smooth_positive_receiving_speed_after_normalizing_at_each_end_even_when_the_native_clock_is_past_directed ord n ns nn
  obtain ⟨center,_,full,_⟩:=A.the_velocity_of_the_same_true_stationary_translate_in_an_original_ordinary_room_is_its_own_strictly_positive_native_clock_speed_times_the_actual_receiving_written_phase ord
  have pc0:P 0=0:=congrArg Prod.snd center
  have pick:ContDiff ℝ ∞ (fun e:E=>(e,(0:ℝ))):=contDiff_id.prodMk contDiff_const
  have pc:ContDiffAt ℝ ∞ P 0:=full.snd.comp (f:=fun e:E=>(e,(0:ℝ))) (g:=fun e:D=>P e.1) 0 (pick.contDiffAt (x:=0))
  let a:=fun e:E=>(f e.2,e.2);let b:=fun e:E=>(f (P e),P e)
  let G:=fun e:E=>((e,f e.2),f (P e))
  have af:ContDiffAt ℝ ∞ (fun e:E=>f e.2) 0:=fs.comp (f:=fun e:E=>e.2) (g:=f) 0 contDiff_snd.contDiffAt
  have bf:ContDiffAt ℝ ∞ (fun e:E=>f (P e)) 0:=(show ContDiffAt ℝ ∞ f (P 0) from pc0.symm ▸ fs).comp 0 pc
  have g0:G 0=0:=Prod.ext (Prod.ext rfl f0) (show f (P 0)=0 by rw [pc0,f0])
  have ac:ContDiffAt ℝ ∞ a 0:=af.prodMk contDiff_snd.contDiffAt
  have bc:ContDiffAt ℝ ∞ b 0:=bf.prodMk pc
  have gc:ContDiffAt ℝ ∞ G 0:=(contDiffAt_id.prodMk af).prodMk bf
  have az:a 0=0:=Prod.ext f0 rfl
  have bz:b 0=0:=Prod.ext (show f (P 0)=0 by rw [pc0,f0]) pc0
  have atA:Tendsto a (𝓝 0) (𝓝 (0:E)):=az ▸ ac.continuousAt.tendsto
  have atB:Tendsto b (𝓝 0) (𝓝 (0:E)):=by simpa only [bz] using bc.continuousAt.tendsto
  have atG:Tendsto G (𝓝 0) (𝓝 (0:X)):=g0 ▸ gc.continuousAt.tendsto
  refine ⟨gt∘G,gg∘G,(show ContDiffAt ℝ ∞ gt (G 0) from g0.symm ▸ st).comp 0 gc,(show ContDiffAt ℝ ∞ gg (G 0) from g0.symm ▸ sg).comp 0 gc,?_⟩
  filter_upwards [atA.eventually labels,atB.eventually labels,atG.eventually land] with e first last fit
  change 0<gg (G e) ∧ gt (G e)∈H.originalCenteredAffineDomain (H.stationaryPhase e.1 (K (a e))) ∧
    H.originalCenteredAffinePhase (H.stationaryPhase e.1 (K (a e))) (gt (G e))=phaseScale (gg (G e)) (K (b e))
  rw [←first,←last]
  exact fit
end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_actual_smooth_observer_on_the_entire_compact_physical_edge_supplies_the_genuine_smooth_affine_stationary_recut_in_every_ordinary_chart_even_if_the_other_labels_are_bifurcating
