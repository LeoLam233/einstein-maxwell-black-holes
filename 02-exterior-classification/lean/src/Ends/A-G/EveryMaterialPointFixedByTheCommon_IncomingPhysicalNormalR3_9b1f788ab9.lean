import C30RSeatEndsEveryTrueCompactAngularBodyHasAUniformlyAdvancingSmoothPhysicalBoostMeasuredInItsOwnMovingNormalFrameR4
import C30RSeatEndsTheOneOriginalStationaryActionHasAGenuineCommonPositiveLabelPeriodAcrossEveryActualMixedComponentWithAMissingMaterialBifurcationOriginR3
import Mathlib.Algebra.Field.Periodic

open Set Function Filter
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- The actual orbit of a material marked point with a positive return is
compact and connected in the separated *material* space, regardless of
whether the whole material open subset is closed.  The forward boost escape
on this particular orbit implies a strict physical normal multiplier.  For
every choice of positive axes at its base point the same number is read
from the original spacetime metric. -/
theorem every_materially_returned_original_corner_point_has_one_gauge_independent_physical_normal_multiplier_strictly_above_one
    (H:ClassificationInput (M:=M) (S:=S))(x:SpaceModel)(xR:H.R<‖x‖)
    (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
    (m:H.originalPhysicalSeparatedDoubleSurface)(T:ℝ)(tp:0<T)
    (ret:H.originalDoubleKillingLabel T m=m):
    let p:=m.val.point;let A:=B m;let D:=H.framePush T p
    ∃a:ℝ,1<a ∧ ∀u:ℝ,0<u→
      D (A.gaugedOutgoing u)=a • A.gaugedOutgoing u ∧
      D (A.gaugedIncoming u)=a⁻¹ • A.gaugedIncoming u ∧
      2*H.g p (D (A.gaugedOutgoing u)) (A.gaugedIncoming u)=a:=by
  classical
  intro p A D
  let X:=H.originalPhysicalSeparatedDoubleSurface
  let P:=H.originalDoubleKillingLabel
  let q:=fun z:X=>z.val.point
  have retP:P T m=m:=ret
  let f:=fun s:ℝ=>P s m
  let K:=range f
  obtain ⟨joint,zeroP,addP,_⟩:=H.the_actual_Killing_action_on_the_original_separated_bifurcation_surface_itself_is_jointly_continuous_has_the_exact_group_law_and_projects_to_the_same_original_spacetime_flow
  have fc:Continuous f:=joint.comp (continuous_id.prodMk continuous_const)
  have periodic:Function.Periodic f T:=by
    intro t
    exact (addP T t m).trans (congrArg (P t) retP)
  have compact:IsCompact K:=by
    change IsCompact (range f)
    rw [←periodic.image_Icc tp 0];exact isCompact_Icc.image fc
  have conn:IsConnected K:=isConnected_range fc
  have inv:∀s z,z∈K→P s z∈K:=by
    intro s z hz;obtain ⟨t,et⟩:=hz
    exact ⟨s+t,(addP t s m).trans (congrArg (P s) et)⟩
  have inside:m∈K:=⟨0,zeroP m⟩
  obtain ⟨ch,h,hp,_,_,_,pos,az,add,_,_,esc⟩:=
    any_genuinely_compact_connected_stationary_invariant_body_of_the_true_original_double_material_surface_has_one_smooth_physical_boost_with_uniform_forward_logarithmic_escape_and_no_supplied_tubes H x xR K compact conn inv B
  let k:=fun z:X=>(B z).gaugedOutgoing (h z)
  let n:=fun z:X=>(B z).gaugedIncoming (h z)
  let a:=fun (s:ℝ)(z:X)=>2*H.g (q (P s z)) (H.framePush s (q z) (k z)) (n (P s z))
  have a0:a 0 m=1:=az m
  have act(s t:ℝ):a (s+t) m=a t m*a s (P t m):=add s t m
  have it(j:ℕ):a ((j:ℝ)*T) m=(a T m)^j:=by
    induction j with
    | zero=>simpa using a0
    | succ j ih=>
      rw [Nat.cast_succ,add_mul,one_mul,act,retP,ih,pow_succ,mul_comm]
  have gain:1<a T m:=by
    obtain ⟨t,_,after⟩:=esc (0:ℝ)
    obtain ⟨j,hj⟩:=exists_nat_ge (t/T)
    have lower:t≤(j:ℝ)*T:=(div_le_iff₀ tp).mp hj
    have strict:0<Real.log (a ((j:ℝ)*T) m):=after _ lower ⟨m,inside⟩
    by_contra! le
    have lo:0≤a ((j:ℝ)*T) m:=(pos _ _).le
    have hi:a ((j:ℝ)*T) m≤1:=by rw [it];exact pow_le_one₀ (show 0≤a T m from (pos T m).le) le
    exact (not_lt_of_ge (Real.log_nonpos lo hi)) strict
  let L:=a T m
  let e:=(A.phase true).2
  have raw:D e=L • e:=by
    have ob:=(((every_chosen_physical_registration_has_its_true_all_time_normal_system H B) h hp).2.1 T m).2.1
    change D (k m)=L • k (P T m) at ob
    rw [retP] at ob
    change D (h m • e)=L • (h m • e) at ob
    have eq:h m • D e=h m • (L • e):=by rw [←D.map_smul,ob,smul_comm L (h m) e]
    simpa only [inv_smul_smul₀ (hp m).ne'] using congrArg (fun v:SpaceTimeModel=>(h m)⁻¹ • v) eq
  refine ⟨L,gain,?_⟩
  intro u up
  let v:=A.gaugedOutgoing u
  let w:=A.gaugedIncoming u
  have outgoing:D v=L • v:=by
    change D (u • e)=L • (u • e)
    rw [D.map_smul,raw,smul_comm]
  have half:H.g p v w=1/2:=(A.each_arbitrarily_gauged_true_outgoing_axis_has_its_own_positive_pair_and_half_normalized_reciprocal_incoming_axis u up).2
  have take:H.g p (L • v) w=L*(H.g p v w):=congrArg (fun z:SpaceTimeModel→L[ℝ]ℝ=>z w) ((H.g p).map_smul L v)
  have measurement:2*H.g p (D v) w=L:=by rw [outgoing,take,half];ring
  have measured:=(((every_chosen_physical_registration_has_its_true_all_time_normal_system H B) (fun _=>u) (fun _=>up)).2.1 T m).2.2
  change D w=(2*H.g (q (P T m)) (D v) ((B (P T m)).gaugedIncoming u))⁻¹ • (B (P T m)).gaugedIncoming u at measured
  rw [retP] at measured
  change D w=(2*H.g p (D v) w)⁻¹ • w at measured
  rw [measurement] at measured
  exact ⟨outgoing,measured,measurement⟩

/-- The very same period of the real component works simultaneously at
ALL of its existing material origins.  The sign is paid separately on each
closed original stationary orbit, without an extra compactness hypothesis
on U, and the coincident physical event of a different label is never used. -/
theorem the_original_mixed_degree_component_has_its_common_label_return_with_strict_physical_normal_expansion_at_every_one_of_its_genuine_material_origins
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)(x:SpaceModel)(xR:H.R<‖x‖):
    let E:=edgeOf R.sectionSet;let X:=H.originalPhysicalSeparatedDoubleSurface
    ∃(P:ℝ→E→E)(k:E→Bool×(M×SpaceTimeModel))(U:Set E)(b:U→X),
      IsOpen U ∧ doubleEdgeOf R⊆U ∧ (∀s y,P s y∈U↔y∈U) ∧ NativeMixedLabelDynamics R P k U b ∧
      (∀y:U,∀n:X,H.OriginalSignedCutRayOrigin (k y.val).1 (k y.val).2 n.val↔n=b y) ∧
      ∀c:edgeComponents R.sectionSet,(c.val∩U).Nonempty→(c.val\U).Nonempty→
        ∃T:ℝ,0<T ∧ (∀y∈c.val,P T y=y) ∧
          (∀y∈c.val,Relation.ReflTransGen H.OriginalSignedGeneratorReadStep ((k y).1,H.stationaryPhase T (k y).2) (k y)) ∧
          ∀y:U,y.val∈c.val→let m:=b y;let q:=m.val.point
            H.originalDoubleKillingLabel T m=m ∧
            ∀B:(z:X)→H.ActualDoubleAxisMark z.val,∃a:ℝ,1<a ∧ ∀u:ℝ,0<u→
              H.framePush T q ((B m).gaugedOutgoing u)=a • (B m).gaugedOutgoing u ∧
              H.framePush T q ((B m).gaugedIncoming u)=a⁻¹ • (B m).gaugedIncoming u ∧
              2*H.g q (H.framePush T q ((B m).gaugedOutgoing u)) ((B m).gaugedIncoming u)=a:=by
  classical
  intro E X
  obtain ⟨P,k,U,b,op,doub,inv,dyn,origin,_,period⟩:=
    the_original_proper_degree_section_itself_supplies_a_common_positive_true_stationary_period_on_each_mixed_component_whose_material_origin_set_is_nontrivial_and_proper R
  refine ⟨P,k,U,b,op,doub,inv,dyn,origin,?_⟩
  intro c mat missing
  obtain ⟨T,tp,ret,ray,fix⟩:=period c mat missing
  exact ⟨T,tp,ret,ray,fun y hy=>⟨fix y hy,fun B=>every_materially_returned_original_corner_point_has_one_gauge_independent_physical_normal_multiplier_strictly_above_one H x xR B (b y) T tp (fix y hy)⟩⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_materially_returned_original_corner_point_has_one_gauge_independent_physical_normal_multiplier_strictly_above_one
#print axioms EMClassification.C30RSeatEnds.the_original_mixed_degree_component_has_its_common_label_return_with_strict_physical_normal_expansion_at_every_one_of_its_genuine_material_origins
