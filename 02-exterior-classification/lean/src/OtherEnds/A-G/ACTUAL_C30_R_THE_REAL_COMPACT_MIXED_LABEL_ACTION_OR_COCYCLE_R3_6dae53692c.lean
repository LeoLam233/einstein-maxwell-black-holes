import TOD6_OTHER_END_ACTUAL_C30R_SIGNED_GENERATOR_LABEL_EQUIVALENCE_HAS_THE_EXACT_ORDINARY_AND_MIXED_NORMAL_FORM_FOR_ALL_PHYSICAL_PHASES_R3

import TOD6_OTHER_END_ACTUAL_A_COMPACT_HAUSDORFF_LABEL_SURFACE_PAYS_ITS_OWN_FINITE_CLOSED_CHART_CORES_AND_GLOBALIZES_THE_LOCAL_ACTION_IN_EVERY_ORIGINAL_CHART_R2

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
variable [MeasurableSpace M][BorelSpace M]
theorem the_compact_actual_mixed_finite_edge_globalizes_the_true_local_Killing_steps_with_arbitrarily_many_switches_of_sheet_from_ordinary_no_return_and_injective_separated_corner_origins
    (H:ClassificationInput (M:=M) (S:=S))
    (C:Set (OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)))(compact:IsCompact C)
    (k:C→Bool×(M×SpaceTimeModel))(atCut:∀x,(k x).2.1=x.val.point)
    {I:Type*}(O:I→Set C)(op:∀i,IsOpen (O i))(cover:∀x:C,∃i,x∈O i)(F:I→ℝ×C→C)
    (geometry:∀i,((∃b,∀x∈O i,(k x).1=b) ∧ InjOn (fun x:C=>x.val.point) (O i) ∧
        ∀x∈O i,∀t∈H.originalCenteredAffineDomain (k x).2,0<t→∀y∈O i,
           (H.originalCenteredAffinePhase (k x).2 t).1≠y.val.point) ∨
      (∃origin:O i→OriginalExteriorSideGerm (originalExteriorSideLabels H.outside),Injective origin ∧
       ∀x:O i,H.OriginalSignedCutRayOrigin (k x.val).1 (k x.val).2 (origin x)))
    (regular:∀i x,x∈O i→F i (0,x)∈O i ∧ ContinuousAt (F i) (0,x))
    (physical:∀i x,x∈O i→∀ᶠ a in 𝓝 ((0:ℝ),x), Relation.ReflTransGen H.OriginalSignedGeneratorReadStep
      ((k a.2).1,H.stationaryPhase a.1 (k a.2).2) (k (F i a))):
    ∃P:ℝ→C→C,(∀x,P 0 x=x) ∧ (∀s t x,P (s+t) x=P s (P t x)) ∧ (∀s x,P (-s) (P s x)=x ∧ P s (P (-s) x)=x) ∧
     (∀i x,x∈O i→(fun a:ℝ×C=>P a.1 a.2)=ᶠ[𝓝 ((0:ℝ),x)]F i) ∧
     ∀t x,Relation.ReflTransGen H.OriginalSignedGeneratorReadStep ((k x).1,H.stationaryPhase t (k x).2) (k (P t x)):=by
  classical
  let :T2Space M:=H.hausdorff
  let :T2Space (OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)):=H.original_exterior_actual_separated_completion_is_Hausdorff
  let :CompactSpace C:=isCompact_iff_compactSpace.mp compact
  let X:=Bool×(M×SpaceTimeModel)
  let R:=Relation.ReflTransGen H.OriginalSignedGeneratorReadStep
  let T:=fun (s:ℝ)(u:X)=>(u.1,H.stationaryPhase s u.2)
  obtain ⟨_,signed,eqv,push⟩:=H.the_true_finite_generator_label_relation_has_an_exact_normal_form_even_when_no_bifurcation_origin_exists_and_is_preserved_by_the_original_entire_stationary_group
  obtain ⟨sa,_,sz⟩:=H.the_true_stationary_action_on_original_physical_phases_composes_with_the_original_time_sum_and_commutes_with_rescaling_the_physical_velocity
  have zero(u:X):T 0 u=u:=Prod.ext rfl (sz _)
  have add(s t:ℝ)(u:X):T t (T s u)=T (t+s) u:=Prod.ext rfl (sa s t _)
  have unique(i:I)(x y:C)(xi:x∈O i)(yi:y∈O i)(related:R (k x) (k y)):x=y:=by
    rcases geometry i with ⟨⟨b,sg⟩,inj,avoid⟩|⟨origin,inj,atOrigin⟩
    · obtain ⟨t,ht,d,dp,read⟩:=(signed (k x) (k y) ((sg x xi).trans (sg y yi).symm)).mp related
      have dest:(H.originalCenteredAffinePhase (k x).2 t).1=y.val.point:=(congrArg Prod.fst read).trans (atCut y)
      rcases lt_trichotomy t 0 with neg|zt|pos
      · obtain ⟨back,backPhase⟩:=H.an_attained_positively_scaled_native_phase_reaches_the_original_launch_with_its_exact_inverse_velocity_multiplier_and_signed_return_time _ _ t d dp ht read
        have eq:(H.originalCenteredAffinePhase (k y).2 (-t*d)).1=x.val.point:=(congrArg Prod.fst backPhase).trans (atCut x)
        exact (avoid y yi _ back (mul_pos (neg_pos.mpr neg) dp) x xi eq).elim
      · subst t
        obtain ⟨A,az⟩:=ht
        have at0:=((H.the_original_maximal_centered_affine_geodesic_is_one_real_physical_phase_on_its_open_signed_parameter_interval_and_restricts_to_every_finite_true_geodesic_patch_with_that_initial_event_and_velocity (k x).2).2.2.2.1 A az).trans A.start
        exact inj xi yi (((atCut x).symm.trans (congrArg Prod.fst at0.symm)).trans dest)
      · exact (avoid x xi _ ht pos y yi dest).elim
    · let a:O i:=⟨x,xi⟩;let b:O i:=⟨y,yi⟩
      have origins:origin a=origin b:=(H.two_genuine_signed_phase_labels_with_the_same_physical_bifurcation_origin_join_by_two_ordinary_rereadings_and_one_real_corner_axis_switch_and_this_criterion_is_exact _ _ _ _ (atOrigin a) (atOrigin b)).mpr related
      exact congrArg Subtype.val (inj origins)
  have F0(i:I)(x:C)(hx:x∈O i):F i (0,x)=x:=by
    have law:R (T 0 (k x)) (k (F i (0,x))):=(physical i x hx).self_of_nhds
    rw [zero] at law
    exact (unique i x _ hx (regular i x hx).1 law).symm
  have Fnear(i:I)(x:C)(hx:x∈O i):Tendsto (F i) (𝓝 ((0:ℝ),x)) (𝓝 x):=by
    have cv:ContinuousAt (F i) (0,x):=(regular i x hx).2
    exact le_trans cv.tendsto (congrArg (fun a:C=>𝓝 a) (F0 i x hx)).le
  have overlap(i j:I)(x:C)(hi:x∈O i)(hj:x∈O j):∀ᶠ a:ℝ×C in 𝓝 (0,x),F i a=F j a:=by
    filter_upwards [(Fnear i x hi).eventually ((op i).mem_nhds hi),(Fnear j x hj).eventually ((op i).mem_nhds hi),physical i x hi,physical j x hj] with a fi fj pi pj
    exact unique i _ _ fi fj (eqv.trans (eqv.symm pi) pj)
  have law(i:I)(x:C)(hx:x∈O i):∀ᶠ a:(ℝ×ℝ)×C in 𝓝 ((0,0),x),F i (a.1.1+a.1.2,a.2)=F i (a.1.1,F i (a.1.2,a.2)):=by
    let base:(ℝ×ℝ)×C:=((0,0),x)
    let inner:=fun a:(ℝ×ℝ)×C=>(a.1.2,a.2)
    let sum:=fun a:(ℝ×ℝ)×C=>(a.1.1+a.1.2,a.2)
    let out:=fun a:(ℝ×ℝ)×C=>(a.1.1,F i (inner a))
    have p:Tendsto inner (𝓝 base) (𝓝 (0,x)):=((continuous_snd.comp continuous_fst).prodMk continuous_snd).tendsto _
    have v:Tendsto sum (𝓝 base) (𝓝 (0,x)):=by
      have cv:Continuous sum:=by dsimp [sum];fun_prop
      have sv:sum base=(0,x):=by dsimp [sum,base];simp
      exact le_trans (cv.tendsto _) (congrArg (fun a:ℝ×C=>𝓝 a) sv).le
    have w:Tendsto out (𝓝 base) (𝓝 (0,x)):=((continuous_fst.comp continuous_fst).tendsto base).prodMk_nhds ((Fnear i x hx).comp p)
    have loc:=physical i x hx
    have into:∀ᶠ a:ℝ×C in 𝓝 (0,x),F i a∈O i:=(Fnear i x hx).eventually ((op i).mem_nhds hx)
    filter_upwards [p.eventually loc,w.eventually loc,v.eventually loc,v.eventually into,w.eventually into] with a inn outer summed inS inW
    have pi:R (T a.1.1 (T a.1.2 (k a.2))) (T a.1.1 (k (F i (inner a)))):=(push _ _ _).mpr inn
    rw [add] at pi
    exact unique i _ _ inS inW (eqv.trans (eqv.symm summed) (eqv.trans pi outer))
  obtain ⟨P,p0,group,inv,reads⟩:=a_compact_Hausdorff_original_label_surface_requires_only_its_pointwise_true_chart_actions_and_germ_cocycles_to_obtain_one_global_action_read_correctly_in_every_original_chart O op cover F F0 (fun i x h=>(regular i x h).2) overlap law
  refine ⟨P,p0,group,inv,reads,?_⟩
  have short(x:C):∀ᶠ t:ℝ in 𝓝 0,R (T t (k x)) (k (P t x)):=by
    obtain ⟨i,hx⟩:=cover x
    have sl:Tendsto (fun t:ℝ=>(t,x)) (𝓝 0) (𝓝 (0,x)):=(continuous_id.prodMk continuous_const).tendsto _
    filter_upwards [sl.eventually (reads i x hx),sl.eventually (physical i x hx)] with t same good
    change P t x=F i (t,x) at same
    rw [same];exact good
  intro t x
  let V:Set ℝ:={s|R (T s (k x)) (k (P s x))}
  have cl(s:ℝ):∀ᶠ w:ℝ in 𝓝 s,w∈V↔s∈V:=by
    have diff:Tendsto (fun w:ℝ=>w-s) (𝓝 s) (𝓝 0):=by
      have cv:Continuous (fun w:ℝ=>w-s):=continuous_id.sub continuous_const
      simpa only [sub_self] using cv.tendsto s
    filter_upwards [diff.eventually (short (P s x))] with w rest
    have old:P (w-s) (P s x)=P w x:=by rw [←group,sub_add_cancel]
    have st:T (w-s) (T s (k x))=T w (k x):=by rw [add,sub_add_cancel]
    rw [old] at rest
    change R (T w (k x)) (k (P w x))↔R (T s (k x)) (k (P s x))
    have same:=push (w-s) (T s (k x)) (k (P s x))
    change R (T (w-s) (T s (k x))) (T (w-s) (k (P s x))) ↔ R (T s (k x)) (k (P s x)) at same
    rw [st] at same
    exact ⟨fun h=>same.mp (eqv.trans h (eqv.symm rest)),fun h=>eqv.trans (same.mpr h) rest⟩
  have opV:IsOpen V:=isOpen_iff_mem_nhds.mpr (fun s hs=>(cl s).mono fun _ w=>w.mpr hs)
  have neg:IsOpen Vᶜ:=isOpen_iff_mem_nhds.mpr (fun s hs=>(cl s).mono fun _ w h=>hs (w.mp h))
  have start:(0:ℝ)∈V:=by change R (T 0 (k x)) (k (P 0 x));rw [zero,p0]
  have all:V=Set.univ:=(show IsClopen V from ⟨isOpen_compl_iff.mp neg,opV⟩).eq_univ ⟨0,start⟩
  have done:t∈V:=all.symm ▸ Set.mem_univ t
  exact done
end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_compact_actual_mixed_finite_edge_globalizes_the_true_local_Killing_steps_with_arbitrarily_many_switches_of_sheet_from_ordinary_no_return_and_injective_separated_corner_origins
