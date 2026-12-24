import C30RSeatEndsWrittenPhysicalLaunch
import C30RSeatEndsSameAngularMotion
import C30RSeatEndsSectionFromGivenRoom
import C30RSeatEndsObserverClock
import C30RSeatEndsStationaryNullTangent
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
set_option maxHeartbeats 0
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- The genuine all-edge recipient of the original section, its true moving
angular isometry on a pure component and the local affine read belong to ONE
and the same marked physical motion.  The two signs are not identified. -/
theorem one_original_R20_chart_gives_the_real_smooth_null_initial_values_and_the_same_stationary_angular_isometry_and_smooth_affine_recipient
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H):
    let E:=edgeOf R.sectionSet
    ∃(F:ℝ→E→E)(k:E→Bool×(M×SpaceTimeModel)),H.IntrinsicMixedFiniteSectionMark E k ∧ Continuous (fun z:ℝ×E=>F z.1 z.2) ∧
     (∀x,F 0 x=x) ∧ (∀s t x,F (s+t) x=F s (F t x)) ∧
     (∀s x,Relation.ReflTransGen H.OriginalSignedGeneratorReadStep ((k x).1,H.stationaryPhase s (k x).2) (k (F s x))) ∧
     ∀up:Bool,let Q:=if up then H else H.horizonTimeReverse
      ∃W:(p:M)→TVec p,(∀x:E,FutureTimelike Q.g Q.timeDirection x.val.point (W x.val.point)) ∧
       ∀c:edgeComponents R.sectionSet,let C:=c.val
        (∀l∈C,l.val.point∈(if up then H.Hplus else H.Hminus))→
        let q:=fun l:C=>l.val.val.point
        let L:=fun x:E=>(x.val.point,horizonObserverNormalize (Q.g x.val.point) (k x).2.2 (W x.val.point))
        ∃(e:C→OpenPartialHomeomorph C (ℝ×ℝ))(B:ChartedSpace (ℝ×ℝ) C)(P:ℝ→C→C),
        letI:ChartedSpace (ℝ×ℝ) C:=B
        let I:=𝓘(ℝ,ℝ×ℝ)
        let g:=H.actualOrdinarySectionForm q
        IsManifold I ∞ C ∧ (∀i,chartAt (ℝ×ℝ) i=e i ∧ e i i=0) ∧
         (∀x,P 0 x=x) ∧ (∀s t x,P (s+t) x=P s (P t x)) ∧
         (∀s x,(P s x).val=F (orientedStationaryTime up s) x.val) ∧
         ContMDiff (RModel.prod I) I ∞ (fun w:ℝ×C=>P w.1 w.2) ∧ (∀s,ContMDiff I I ∞ (P s)) ∧
         (∀x (v:TangentSpace I x),v≠0→0<g x v v) ∧
         (∀s x (u v:TangentSpace I x),g (P s x) (mfderiv I I (P s) x u) (mfderiv I I (P s) x v)=g x u v) ∧
         ContMDiff I STModel ∞ q ∧
         (∀i,ContDiffAt ℝ ∞ (fun y:ℝ×ℝ=>phaseIn (q i) (L ((e i).symm y).val)) 0 ∧
             ∀ᶠ y:ℝ×ℝ in 𝓝 0,(L ((e i).symm y).val).1∈(extChartAt STModel (q i)).source) ∧
         ∀i,∃a:OriginalOneSheetWidePlane→ℝ×ℝ,ContDiffAt ℝ ∞ a 0 ∧
          ∀ᶠ w:OriginalOneSheetWidePlane in 𝓝 0,let x: C:=(e i).symm w.2
            ActualAffineRead Q (Q.stationaryPhase w.1 (L x.val)) (L (P w.1 x).val) (a w):=by
  classical
  intro E
  letI : T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
  obtain ⟨F,fc,zf,gf,_,exactP⟩:=the_full_R20_edge_has_an_intrinsic_all_time_action_and_exactly_one_physical_angular_recipient_across_any_number_of_axis_changes R
  obtain ⟨k,mk,_⟩:=H.the_whole_actual_finite_edge_owns_a_single_intrinsic_signed_mark_and_reads_ordinary_nonreturn_and_both_double_feet_from_the_true_terminal_selected_side_at_each_given_label R.sectionSet R.acausal
  refine ⟨F,k,mk,fc,zf,gf,fun s x=>((exactP k k mk mk s x).1 (F s x)).mpr rfl,?_⟩
  intro up Q
  let K:=OriginalExteriorSideGerm.point '' E
  obtain ⟨W,wt,wr,aff⟩:=one_global_physical_observer_gives_the_true_smooth_stationary_affine_germ_for_every_intrinsic_mark_in_every_native_ordinary_chart Q K (R.mixed.1.image OriginalExteriorSideGerm.point_continuous)
  refine ⟨W,fun x=>wt _ ⟨x.val,x.property,rfl⟩,?_⟩
  intro c C ord q L
  obtain ⟨A,e,B,P,man,chart,reads,tgt,zero,law,inv,joint,times,phys,loc⟩:=
    sign_pure_physical_component_has_smooth_all_time_generator_action R c up ord
  letI nativeChart : ChartedSpace (ℝ×ℝ) ↥C:=B
  letI nativeManifold : IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ ↥C:=man
  obtain ⟨l,eq⟩:=c.property
  have compact:IsCompact C:=by
    change IsCompact c.val;rw [←eq]
    exact ((H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 l).2.1
  let compactC:CompactSpace C:=isCompact_iff_compactSpace.mp compact
  have ofQ(x:C):q x∈Q.Hplus:=by
    have hp:=ord x.val x.property
    cases up
    · exact ⟨H.horizonTimeReverse_future_horizon.symm ▸ hp.1,H.horizonTimeReverse_chronoFuture.symm ▸ hp.2⟩
    · exact hp
  have cent(i:C):i∈(e i).source:=by rw [←chart i];exact mem_chart_source (ℝ×ℝ) i
  let Z:=fun (i:C)(w:OriginalOneSheetWidePlane)=>((A i).read (Q.flow.eval w.1 ((A i).toPhysical (0,(w.2,0))))).2.1
  let E₀:=OriginalOneSheetWidePlane
  have localData(i:C):(e i i=0) ∧ ∃a:E₀→ℝ×ℝ,ContDiffAt ℝ ∞ a 0 ∧
    ∀ᶠ w:E₀ in 𝓝 0,let x: C:=(e i).symm w.2
       F (orientedStationaryTime up w.1) x.val=((e i).symm (Z i w)).val ∧
       ActualAffineRead Q (Q.stationaryPhase w.1 (L x.val)) (L (F (orientedStationaryTime up w.1) x.val)) (a w):=by
    obtain ⟨ez,f,fz,fs,rep⟩:=any_centered_true_ordinary_screen_of_the_actual_marked_cut_recovers_its_own_smooth_height_and_its_genuine_physical_section_germ_from_the_original_reader q i ofQ (A i) (e i) (cent i) (reads i) (tgt i (e i i) ((e i).map_source (cent i)))
    have target:(0:ℝ×ℝ)∈(e i).target:=ez ▸ (e i).map_source (cent i)
    have rev:(e i).symm (0:ℝ×ℝ)=i:=by rw [←ez];exact (e i).left_inv (cent i)
    let RR:=fun y:ℝ×ℝ=>((e i).symm y).val
    have ic:ContinuousAt (e i).symm (0:ℝ×ℝ):=(e i).symm.continuousOn.continuousAt ((e i).open_target.mem_nhds target)
    have rtc:Tendsto RR (𝓝 (0:ℝ×ℝ)) (𝓝 i.val):=by
      have eq0:RR 0=i.val:=congrArg Subtype.val rev
      exact eq0 ▸ (continuous_subtype_val.continuousAt.comp ic).tendsto
    exact ⟨ez,the_original_observer_and_the_physical_stationary_generator_recipient_are_smooth_in_the_chosen_section_reconstruction_not_just_in_some_other_chart R F k mk (fun s x y=>(exactP k k mk mk s x).1 y) up W i.val (ord i.val i.property) aff (A i) f RR fz fs rtc rep⟩
  have germ(i:C):∀ᶠ s:ℝ in 𝓝 0,F (orientedStationaryTime up s) i.val=(P s i).val:=by
    obtain ⟨ez,a,_,read⟩:=localData i
    have rev:(e i).symm (0:ℝ×ℝ)=i:=by rw [←ez];exact (e i).left_inv (cent i)
    have a0:Tendsto (fun s:ℝ=>(s,(0:ℝ×ℝ))) (𝓝 0) (𝓝 (0:E₀)):= (continuous_id.prodMk continuous_const).tendsto 0
    have i0:Tendsto (fun s:ℝ=>(s,i)) (𝓝 0) (𝓝 ((0:ℝ),i)):= (continuous_id.prodMk continuous_const).tendsto 0
    filter_upwards [a0.eventually read,i0.eventually (loc i)] with s h g
    have u:F (orientedStationaryTime up s) i.val=((e i).symm (Z i (s,0))).val:=by simpa only [rev] using h.1
    have v:e i (P s i)=Z i (s,0):=by
      change e i (P s i)=((A i).read (Q.flow.eval s ((A i).toPhysical 0))).2.1
      rw [(A i).to_zero];exact g.2
    exact u.trans (congrArg (fun z:C=>z.val) ((congrArg (e i).symm v).symm.trans ((e i).left_inv g.1)))
  have timeAdd(s t:ℝ):orientedStationaryTime up (s+t)=orientedStationaryTime up s+orientedStationaryTime up t:=by cases up <;> simp [orientedStationaryTime,add_comm]
  have fc':Continuous (fun w:ℝ×E=>F (orientedStationaryTime up w.1) w.2):=fc.comp (((stationary_oriented_time_continuous up).comp continuous_fst).prodMk continuous_snd)
  have ident:=locally_intertwined_physical_label_flows_agree_globally_on_each_actual_stationary_trajectory (fun s=>F (orientedStationaryTime up s)) P (fun x:C=>x.val) continuous_subtype_val fc' joint.continuous (fun s t y=>(timeAdd s t) ▸ gf _ _ y) law germ
  let I:=𝓘(ℝ,ℝ×ℝ)
  have equation:=@ClassificationInput.the_real_stationary_action_on_the_actual_selected_ordinary_finite_edge_preserves_the_same_physical_pullback_metric_of_its_true_section_at_every_real_time M S _ _ _ _ _ _ Q ↥C _ B man compactC q ofQ A e chart reads tgt P zero law loc
  have posQ:=@ClassificationInput.the_true_section_form_of_the_centered_ordinary_finite_edge_is_positive_definite_because_its_native_angle_derivative_is_the_invertible_actual_chart_row M S _ _ _ _ _ _ Q ↥C _ B man q ofQ A e chart reads phys
  have same:Q.g=H.g:=by cases up <;> rfl
  have eqform(x:C)(u v:TangentSpace I x):Q.actualOrdinarySectionForm q x u v=H.actualOrdinarySectionForm q x u v:=by
    change Q.g (q x) _ _=H.g (q x) _ _;rw [same]
  refine ⟨e,B,P,man,fun i=>⟨chart i,(localData i).1⟩,zero,law,fun s x=>(ident s x).symm,joint,times,fun x v nv=>lt_of_lt_of_eq (posQ x v nv) (eqform x v v),?_,phys,?_,?_⟩
  · intro s x u v
    exact (eqform _ _ _).symm.trans (((equation.2.2 s).2 x u v).trans (eqform _ _ _))
  · intro i
    let p:=q i;let D0:=e i;let RR:=fun y:ℝ×ℝ=>(D0.symm y).val
    obtain ⟨ez,f,fz,fs,rep⟩:=any_centered_true_ordinary_screen_of_the_actual_marked_cut_recovers_its_own_smooth_height_and_its_genuine_physical_section_germ_from_the_original_reader q i ofQ (A i) D0 (cent i) (reads i) (tgt i (D0 i) (D0.map_source (cent i)))
    have center:D0.symm (0:ℝ×ℝ)=i:=by rw [←ez];exact D0.left_inv (cent i)
    have target:(0:ℝ×ℝ)∈D0.target:=ez ▸ D0.map_source (cent i)
    have cont:ContinuousAt D0.symm (0:ℝ×ℝ):=D0.symm.continuousOn.continuousAt (D0.open_target.mem_nhds target)
    have rt:Tendsto RR (𝓝 0) (𝓝 i.val):=(congrArg Subtype.val center) ▸ (continuous_subtype_val.continuousAt.comp cont).tendsto
    have mark:=rt.eventually (mk.an_ordinary_point_has_a_whole_relative_neighborhood_with_one_physical_sign_and_the_correct_intrinsic_future_generator_for_that_orientation (the_actual_finite_horizon_edge_lies_on_the_two_original_closed_horizons R) i.val up (ord i.val i.property))
    let j:=fun y:ℝ×ℝ=>(A i).actualTimeAngleSweep (f y,y)
    let v:=fun y:ℝ×ℝ=>(k (RR y)).2.2
    let ps:=fun y:ℝ×ℝ=>(j y,horizonObserverNormalize (Q.g (j y)) (v y) (W (j y)))
    have src:∀ᶠ y in 𝓝 (0:ℝ×ℝ),j y∈Q.Hplus ∧ FutureTimelike Q.g Q.timeDirection (j y) (W (j y)) ∧ Q.trueOrientedOrdinaryHorizonVelocity (j y) (v y):=by
      filter_upwards [rep,mark] with y eq h
      have eq':(RR y).val.point=j y:=eq
      rw [←eq']; exact ⟨h.2.1,wt _ ⟨(RR y).val,(RR y).property,rfl⟩,h.2.2⟩
    have seeded:=the_same_native_section_graph_and_smooth_future_observer_give_the_joint_true_written_position_and_normalized_physical_velocity_of_every_intrinsic_one_sheet_launch Q p (ofQ i) (A i) W (wt _ ⟨i.val.val,i.val.property,rfl⟩) wr f fz fs v src
    have eqs:∀ᶠ y in 𝓝 (0:ℝ×ℝ),L (RR y)=ps y:=by
      filter_upwards [rep] with y h
      have eq':(RR y).val.point=j y:=h
      exact congrArg (fun m:M=>(m,horizonObserverNormalize (Q.g m) (v y) (W m))) eq'
    refine ⟨seeded.1.congr_of_eventuallyEq (eqs.mono (fun y v=>congrArg (phaseIn p) v)),?_⟩
    filter_upwards [eqs,seeded.2] with y eq hy
    change (L (RR y)).1∈(extChartAt STModel p).source
    rwa [eq]
  · intro i
    obtain ⟨_,a,sm,reg⟩:=localData i
    exact ⟨a,sm,reg.mono (fun w h=>by dsimp only;rw [←ident];exact h.2)⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.one_original_R20_chart_gives_the_real_smooth_null_initial_values_and_the_same_stationary_angular_isometry_and_smooth_affine_recipient
