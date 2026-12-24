import C30RSeatEndsTheDistanceToTheTrueFixedOrMissingSetNeedsAFlowBoxOnlyAtItsMovingPositiveLevelsAndGivesAnExactReturnThereR4
import C30RSeatEndsZeroVelocityOfTheActualAngularActionAtOneMarkFixesThatSameMarkForEveryOriginalTimeR3
import C30RSeatEndsTod6.C30RSeatEndsANonzeroOriginalStationaryAngularVelocityHasItsOwnActualTransverseFlowRectangleInsideAnyMarkedOpenRoomR3
import C30RSeatEndsTheActualStraightTransverseLineInOneSmoothAngularChartHasAUniformIntrinsicDistanceBoundOnAnOpenIntervalR9
import C30RSeatEndsANonemptyProperMissingOriginSetGivesAnExactPositiveReturnUsingOnlyTheRealTransverseStationaryFlowboxesAndTheirIntrinsicDistanceR2
open Set Function Filter Metric Manifold Bundle
open scoped Manifold Topology ContDiff NNReal ENNReal Bundle
namespace EMClassification.C30RSeatEnds
noncomputable section
local notation "Y" => ℝ×ℝ
local notation "I" => 𝓘(ℝ,ℝ×ℝ)
local notation "R" => 𝓘(ℝ,ℝ)
variable {E:Type*}[TopologicalSpace E][ChartedSpace (ℝ×ℝ) E][IsManifold I ∞ E][T3Space E]

/-- The fixed-point branch of the physical stationary vector requires no
auxiliary angular rotation law: the true common fixed locus is a closed
invariant proper set unless the WHOLE component is already fixed.  On its
complement the physical time velocity never vanishes. -/
theorem every_genuine_mixed_component_with_a_nontrivial_closed_region_of_missing_origins_is_fixed_entirely_or_has_a_true_positive_exact_return_at_a_mark_with_nonzero_stationary_generator
    (g:ContinuousRiemannianMetric Y (TangentSpace I : E→Type _))
    (P:ℝ→E→E)(group:∀s t x,P (s+t) x=P s (P t x))(zero:∀x,P 0 x=x)
    (joint:ContMDiff (ModelWithCorners.prod R I) I ∞ (fun a:ℝ×E=>P a.1 a.2))
    (tensor:∀s x v,g.inner (P s x) (mfderiv I I (P s) x v) (mfderiv I I (P s) x v)=g.inner x v v)
    (K:Set E)(opened:IsOpen K)(conn:IsConnected K)(cp:IsCompact K)(pres:∀s (x:K),P s x.val∈K)
    (W:Set K)(closed:IsClosed W)(inhabited:W.Nonempty)(outside:Wᶜ.Nonempty)
    (same:∀s (x:K), (⟨P s x.val,pres s x⟩:K)∈W↔x∈W)
    : (∀(t:ℝ)(x:K),P t x.val=x.val) ∨ ∃(x:K)(T:ℝ),0<T ∧ P T x.val=x.val ∧
      deriv (fun s:ℝ=>chartAt Y x.val (P s x.val)) 0≠0:=by
  classical
  let Q:=fun (s:ℝ)(x:K)=>(⟨P s x.val,pres s x⟩:K)
  have add(s t:ℝ)(x:K):Q (s+t) x=Q s (Q t x):=Subtype.ext (group s t x.val)
  have idQ(x:K):Q 0 x=x:=Subtype.ext (zero x.val)
  letI :MetricSpace K:=nativeConnectedAngularMetric g K conn.isPreconnected
  letI :CompactSpace K:=isCompact_iff_compactSpace.mp cp
  letI :ConnectedSpace K:=Subtype.connectedSpace conn
  letI :RiemannianBundle (TangentSpace I : E→Type _):=⟨g.toRiemannianMetric⟩
  have smooth(s:ℝ):ContMDiff I I 1 (P s):=by
    have ev : ContMDiff I (ModelWithCorners.prod R I) ∞ (fun x:E=>(s,x)) := contMDiff_const.prodMk contMDiff_id
    have full : ContMDiff I I ∞ (P s) := joint.comp ev
    exact full.of_le (by simp)
  have iso:∀s,Isometry (Q s):=the_original_time_group_of_a_smooth_positive_angular_metric_acts_by_actual_intrinsic_distance_isometries_on_each_invariant_connected_component g P group zero smooth tensor K conn.isPreconnected pres
  by_cases stationary:∀(t:ℝ)(x:K),P t x.val=x.val
  · exact Or.inl stationary
  right
  let Z:Set K:={x|∀s:ℝ,Q s x=x}
  have zc:IsClosed Z:=by
    have eq:Z=⋂s:ℝ,{x:K|Q s x=x}:=by ext x;simp [Z]
    rw [eq];exact isClosed_iInter (fun s=>isClosed_eq (iso s).continuous continuous_id)
  have zi(s:ℝ)(x:K):Q s x∈Z↔x∈Z:=by
    constructor
    · intro h t; apply (iso s).injective
      calc Q s (Q t x)=Q t (Q s x):=by rw [←add,←add,add_comm]
           _=Q s x:=h t
    · intro h t
      calc Q t (Q s x)=Q s (Q t x):=by rw [←add,←add,add_comm]
           _=Q s x:=congrArg (Q s) (h t)
  have outsideZ:Zᶜ.Nonempty:=by
    by_contra h
    apply stationary; intro s x
    have z:x∈Z:=by by_contra n;exact h ⟨x,n⟩
    exact congrArg Subtype.val (z s)
  have moving(x:K)(notZ:x∉Z):deriv (fun s:ℝ=>chartAt Y x.val (P s x.val)) 0≠0:=by
    intro zz
    have h:∀t:ℝ,P t x.val=x.val:= (vanishing_of_the_true_chart_velocity_of_a_jointly_smooth_original_stationary_action_is_equivalent_to_the_same_mark_being_fixed_for_every_native_time P group zero joint x.val).1 zz
    exact notZ (fun t=>Subtype.ext (h t))
  obtain ⟨V,vc,v1,v2,vi,vm⟩:∃V:Set K,IsClosed V ∧ V.Nonempty ∧ Vᶜ.Nonempty ∧
      (∀s x,Q s x∈V↔x∈V) ∧ ∀x:K,x∉V→x∉Z:=by
    by_cases inhabitedZ:Z.Nonempty
    · exact ⟨Z,zc,inhabitedZ,outsideZ,zi,fun _ h=>h⟩
    · exact ⟨W,closed,inhabited,outside,same,fun x _ hx=>inhabitedZ ⟨x,hx⟩⟩
  have image(s:ℝ):Q s '' V=V:=by
    ext x;constructor
    · rintro ⟨z,hz,rfl⟩;exact (vi s z).2 hz
    · intro hw
      refine ⟨Q (-s) x,(vi (-s) x).2 hw,?_⟩
      rw [←add,add_neg_cancel,idQ]
  have boxes:∀x:↥(Vᶜ : Set K),Nonempty (RealAngularFlowRectangle Q x.val):=by
    intro xx
    let x:K:=xx.val
    have activeVelocity:=moving x (vm x xx.property)
    let c:=chartAt Y x.val
    let u:=deriv (fun s:ℝ=>c (P s x.val)) 0
    let w:Y:=(-u.2,u.1)
    let f:=fun t:ℝ=>c.symm (c x.val+t • w)
    obtain ⟨d,dp,C,_,price⟩:=the_straight_transverse_curve_in_the_same_real_angular_chart_is_uniformly_lipschitz_in_true_path_distance_for_all_pairs_in_a_small_open_interval g x.val w
    obtain ⟨a,ap,b,bp,cut,h,src,target,_,real,center⟩:=a_nonzero_original_angular_velocity_constructs_an_exact_real_product_flow_rectangle_using_its_genuine_time_and_an_actual_transverse_angular_line P zero joint x.val activeVelocity K opened x.property d dp
    let span:=Ioo (-b) b
    have restrict(t:ℝ)(ht:t∈span):t∈Ioo (-d) d:=⟨(neg_le_neg cut).trans_lt ht.1,ht.2.trans_le cut⟩
    have zs(t:ℝ)(ht:t∈span):((0:ℝ),t)∈h.source:=src.symm ▸ ⟨⟨neg_lt_zero.mpr ap,ap⟩,ht⟩
    have fK(t:ℝ)(ht:t∈span):f t∈K:=by
      have eq:h (0,t)=f t:=(real _ (zs t ht)).trans (zero _)
      exact eq ▸ target (h.map_source (zs t ht))
    let line:ℝ→K:=fun t=>if z:f t∈K then ⟨f t,z⟩ else x
    have active(t:ℝ)(ht:t∈span):(line t).val=f t:=by simp [line,fK t ht]
    let incl:=opened.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val:K→E)
    have inclv(z:K):incl z=z.val:=congrFun (opened.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_apply _) z
    have isr(z:K):z∈incl.source:=by rw [opened.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_source];exact mem_univ z
    have covered(z:E)(hz:z∈K):z∈incl.target:=by
      have t:=incl.map_source (isr ⟨z,hz⟩)
      rwa [inclv] at t
    have back(z:E)(hz:z∈K):(incl.symm z).val=z:=(inclv _).symm.trans (incl.right_inv (covered z hz))
    let B:=h.trans incl.symm
    have Bsource:B.source=h.source:=by ext t;exact ⟨fun s=>s.1,fun s=>⟨s,covered _ (target (h.map_source s))⟩⟩
    have zin:((0:ℝ),0)∈B.source:=Bsource.symm ▸ zs _ ⟨neg_lt_zero.mpr bp,bp⟩
    have b0:B (0,0)=x:=Subtype.ext ((back _ (target (h.map_source (Bsource ▸ zin)))).trans center)
    have bb(v:Y)(hv:v∈B.source):v.2∈span:=((Bsource.trans src) ▸ hv).2
    have ordered(i:ℝ)(hi:i∈span)(j:ℝ)(hj:j∈span):uIcc i j⊆span:=by
      rcases le_total i j with ij|ji
      · rw [uIcc_of_le ij];exact fun t h=>⟨hi.1.trans_le h.1,h.2.trans_lt hj.2⟩
      · rw [uIcc_of_ge ji];exact fun t h=>⟨hj.1.trans_le h.1,h.2.trans_lt hi.2⟩
    have here : x ∈ B.target := by rw [← b0]; exact B.map_source zin
    refine ⟨⟨B,line,span,here,fun t ht=>Bsource.symm ▸ zs t ht,bb,ordered,?_,?_⟩⟩
    · intro v hv
      apply Subtype.ext
      change (incl.symm (h v)).val=P v.1 (line v.2).val
      rw [back _ (target (h.map_source (Bsource ▸ hv))),real v (Bsource ▸ hv),active v.2 (bb v hv)]
    · intro i hi j hj
      refine ⟨C,?_⟩
      intro z hz v hv
      change riemannianEDist I (line z).val (line v).val≤(C:ℝ≥0∞)*edist z v
      have sz:=ordered i hi j hj hz
      have sv:=ordered i hi j hj hv
      rw [active z sz,active v sv]
      exact price z v (restrict z sz) (restrict v sv)
  let B:=fun x:↥(Vᶜ : Set K)=>(boxes x).some
  obtain ⟨x,hx,T,tp,ret⟩:=a_nontrivial_closed_stationary_region_with_flowboxes_only_on_its_complement_has_an_exact_positive_time_return_at_a_point_strictly_outside_that_region Q add idQ iso V vc v1 v2 image B
  exact ⟨x,T,tp,congrArg Subtype.val ret,moving x (vm x hx)⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_genuine_mixed_component_with_a_nontrivial_closed_region_of_missing_origins_is_fixed_entirely_or_has_a_true_positive_exact_return_at_a_mark_with_nonzero_stationary_generator
