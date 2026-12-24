import C30RSeatEndsEveryMaterialPointFixedByTheCommonOriginalLabelPeriodHasStrictlyExpandingOutgoingAndReciprocallyContractingIncomingPhysicalNormalR3
import C30RSeatEndsTheOriginalMeasuredBoostOnActualMarkedMaterialHasItsCovariantLogDifferentialInAnyTwoGenuineMovingAngleCoordinatesR5
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.LocallyConstant.Basic

open Set Function Filter Metric
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- This is the local constancy on ACTUAL material origins in C30R L2218.
The positive gauges of the supplied registrations need not be continuous.
Around each origin we use a smooth observer gauge on one open room.  In
the same true material chart the stationary return fixes the base map;
the two measured normal connection terms are literally the same. Passing
from the observer measurement back to the original registrations involves
only an already fixed point, so no new global gauge or cut is introduced. -/
theorem on_every_open_pointwise_returning_region_of_actual_material_origins_the_gauge_independent_outgoing_multiplier_is_locally_constant_and_strictly_greater_than_one
    (H:ClassificationInput (M:=M) (S:=S))(x:SpaceModel)(xR:H.R<‖x‖)
    (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
    (T:ℝ)(T0:0<T)(W:Set H.originalPhysicalSeparatedDoubleSurface)(wo:IsOpen W)
    (fix:∀z∈W,H.originalDoubleKillingLabel T z=z):
    let q:=fun z:H.originalPhysicalSeparatedDoubleSurface=>z.val.point
    let a:=fun z:W=>2*H.g (q z.val) (H.framePush T (q z.val) ((B z.val).gaugedOutgoing 1)) ((B z.val).gaugedIncoming 1)
    IsLocallyConstant a ∧ (∀z,1<a z) ∧ ∀K:Set W,IsPreconnected K→∀i∈K,∀j∈K,a i=a j:=by
  classical
  intro q a
  let X:=H.originalPhysicalSeparatedDoubleSurface
  let Y:=ℝ×ℝ
  let I:=𝓘(ℝ,Y)
  let P:=H.originalDoubleKillingLabel
  have one(z:W):1<a z:=by
    obtain ⟨v,gt,reads⟩:=every_materially_returned_original_corner_point_has_one_gauge_independent_physical_normal_multiplier_strictly_above_one H x xR B z.val T T0 (fix _ z.property)
    have ident : a z=v := (reads 1 one_pos).2.2
    rw [ident];exact gt
  have lc:IsLocallyConstant a:=by
    apply (IsLocallyConstant.iff_eventually_eq a).mpr
    intro m
    obtain ⟨ch,O,_,h,man,qs,ps,_,oo,around,_,hp,_,_,axes⟩:=
      there_is_a_single_physical_moving_boost_system_with_two_smooth_observer_normalized_axis_fields_on_an_open_region_containing_any_original_compact_material_family H {m.val} isCompact_singleton B
    letI :ChartedSpace Y X:=ch
    letI :IsManifold I ∞ X:=man
    let e:=chartAt Y m.val
    let c:Y→X:=e.symm
    let k:=fun z:X=>(B z).gaugedOutgoing (h z)
    let n:=fun z:X=>(B z).gaugedIncoming (h z)
    let M₀:=fun z:ℝ×X=>2*H.g (q (P z.1 z.2)) (H.framePush z.1 (q z.2) (k z.2)) (n (P z.1 z.2))
    let f:=fun t:Y=>M₀ (T,c t)
    let F:=Real.log∘f
    have reads(w:W):M₀ (T,w.val)=a w:=by
      obtain ⟨v,_,all⟩:=every_materially_returned_original_corner_point_has_one_gauge_independent_physical_normal_multiplier_strictly_above_one H x xR B w.val T T0 (fix _ w.property)
      change 2*H.g (q (P T w.val)) (H.framePush T (q w.val) (k w.val)) (n (P T w.val))=a w
      rw [show P T w.val=w.val from fix _ w.property]
      exact ((all (h w.val) (hp w.val)).2.2).trans ((all 1 one_pos).2.2).symm
    have es:m.val∈e.source:=mem_chart_source _ _
    have et:e m.val∈e.target:=e.map_source es
    have back:c (e m.val)=m.val:=e.left_inv es
    have coc(z:Y)(hz:z∈e.target):ContMDiffAt I I ∞ c z:=
      (contMDiffOn_chart_symm (I:=I) (x:=m.val)).contMDiffAt (e.open_target.mem_nhds hz)
    let V:=q ⁻¹' O
    have ov:IsOpen V:=oo.preimage qs.continuous
    have mv:m.val∈V:=around ⟨m.val,Set.mem_singleton m.val,rfl⟩
    have smooth:=the_actual_measured_stationary_normal_gain_is_jointly_smooth_where_its_source_and_recipient_lie_in_the_one_physical_observer_footprint H q P k n V qs ps (fun _ _=>rfl) (fun v hv=>(axes v hv).1)
    have room:∀ᶠ t:Y in 𝓝 (e m.val),t∈e.target ∧ c t∈W ∧ c t∈V:=by
      have pin:c (e m.val)∈W∩V:=back.symm ▸ ⟨m.property,mv⟩
      filter_upwards [e.open_target.mem_nhds et,(coc _ et).continuousAt.eventually ((wo.inter ov).mem_nhds pin)] with t ht ht'
      exact ⟨ht,ht'.1,ht'.2⟩
    obtain ⟨r,rp,sub⟩:=Metric.mem_nhds_iff.mp room
    let ball:=Metric.ball (e m.val) r
    have onBall(t:Y)(ht:t∈ball):DifferentiableAt ℝ F t ∧ fderiv ℝ F t=0:=by
      obtain ⟨ct,hit,world⟩:=sub ht
      let p:=q (c t)
      let a₀:=extChartAt STModel p
      have ce:=coc t ct
      have sr:ContMDiffAt I STModel ∞ (q∘c) t:=qs.contMDiffAt.comp t ce
      have we:ContMDiffAt STModel 𝓘(ℝ,SpaceTimeModel) ∞ a₀ p:=contMDiffAt_extChartAt' (mem_chart_source _ _)
      have jr:DifferentiableAt ℝ (a₀∘q∘c) t:=(contMDiffAt_iff_contDiffAt.mp (we.comp t sr)).differentiableAt (by simp)
      have kr:DifferentiableAt ℝ (fun z:Y=>chartForward p (q (c z)) (k (c z))) t:=
        (contMDiffAt_iff_contDiffAt.mp (((axes (c t) world).1.1).comp t ce)).differentiableAt (by simp)
      have same:P T (c t)=c t:=fix _ hit
      have inside:P T (c t)∈V:=same.symm ▸ world
      let a₁:Y→ℝ×X:=fun v=>(T,c v)
      have ja:ContMDiffAt I (RModel.prod I) ∞ a₁ t:=contMDiffAt_const.prodMk ce
      have ga:ContMDiffAt (RModel.prod I) RModel ∞ M₀ (a₁ t):=smooth (T,c t) world inside
      have sa:ContMDiffAt I RModel ∞ (M₀∘a₁) t:=ga.comp t ja
      have da:DifferentiableAt ℝ f t:=(contMDiffAt_iff_contDiffAt.mp sa).differentiableAt (by simp)
      have fp:0<f t:=by
        change 0<M₀ (T,c t)
        rw [reads ⟨c t,hit⟩];exact zero_lt_one.trans (one ⟨c t,hit⟩)
      have stay:∀ᶠ z in 𝓝 t,P T (c z)=c (id z):=(ce.continuousAt.eventually (wo.mem_nhds hit)).mono (fun v h=>fix _ h)
      refine ⟨(Real.differentiableAt_log fp.ne').comp t da,?_⟩
      apply ContinuousLinearMap.ext; intro v
      have cancel:=every_registered_material_time_and_two_actual_angular_writers_read_the_true_measured_original_normal_gain_with_their_own_connection_difference H B h hp T c c (id:Y→Y) t ce.continuousAt ce.continuousAt stay differentiableAt_id jr kr jr kr da v
      simpa [F,f,M₀,k,n,p,a₀,fderiv_id] using cancel
    have const(w:Y)(hw:w∈ball):F w=F (e m.val):=by
      apply (convex_ball (e m.val) r).is_const_of_fderivWithin_eq_zero (fun t ht=>(onBall t ht).1.differentiableWithinAt) _ hw (Metric.mem_ball_self rp)
      intro t ht;rw [fderivWithin_of_isOpen Metric.isOpen_ball ht,(onBall t ht).2]
    have ec:ContinuousAt (fun w:W=>e w.val) m:=(e.continuousAt es).comp continuous_subtype_val.continuousAt
    filter_upwards [ec.eventually (Metric.ball_mem_nhds (e m.val) rp),continuous_subtype_val.continuousAt.eventually (e.open_source.mem_nhds es)] with w bw sw
    have z:=const (e w.val) bw
    change Real.log (M₀ (T,c (e w.val)))=Real.log (M₀ (T,c (e m.val))) at z
    rw [show c (e w.val)=w.val from e.left_inv sw,back,reads w,reads m] at z
    have eq:=congrArg Real.exp z
    simpa [Real.exp_log (zero_lt_one.trans (one w)),Real.exp_log (zero_lt_one.trans (one m))] using eq
  exact ⟨lc,one,fun _ K i hi j hj=>lc.apply_eq_of_isPreconnected K hi hj⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.on_every_open_pointwise_returning_region_of_actual_material_origins_the_gauge_independent_outgoing_multiplier_is_locally_constant_and_strictly_greater_than_one
