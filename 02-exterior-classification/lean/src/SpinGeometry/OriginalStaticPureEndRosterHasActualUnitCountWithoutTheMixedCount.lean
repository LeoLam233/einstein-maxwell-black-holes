import C30RSeatSpin.OriginalTimelikeKillingOrbitsMeetItsActualAcausalSectionAtMostOnce
import C30RSeatEndsEachPureOriginalCountedSourceKeepsTheSameSignedSpacetimeInversesAndItsWholeSeparatedForwardOwnershipOverTheNativeAngularComponentR7
import C30RSeatEndsTheSamePhysicalSectionHasDisjointOriginalLabelledCountingRoomsOutsideOneHonestCompactQuotientRemainderBeforeCountingAnyReferenceFibreR2
import C30RSeatEndsTrueRecutContinuity
import C30RSeatEndsActualComponentCases
import C30RSeatEndsActualFiniteCountAtEveryDeepOrbit
import TOD6_OTHER_END_ACTUAL_C30R_THE_NATIVE_FINITE_SECTION_AND_ITS_BALANCED_REFERENCE_HAVE_IDENTICAL_PROJECTED_RADIUS_LAYERS_BY_THE_INTERMEDIATE_VALUE_THEOREM_ON_THE_ACTUAL_MOVING_ANGLE_ORBIT_EVEN_FOR_UNBOUNDED_HEIGHT
import TOD6_OTHER_END_ACTUAL_C30R_EVERY_ORIGINAL_STATIONARY_ORBIT_IN_THE_ENTIRE_OUTER_COMMUNICATION_DOMAIN_INTERSECTS_THE_SAME_DISTINGUISHED_SMOOTH_ACAUSAL_SECTION_FROM_THE_ORIGINAL_CUT_BY_THE_SIGNED_DEGREE_AT_ITS_OWN_TARGET_TEST_R2

/-!
Static-specific unit count on the original signed-degree section. Each
recut surjects onto its own material angular layer before taking the
quotient. Timelike stationary orbits meet the acausal section only once.
True disjoint separated label rooms and the actual same-section local
injectivity then identify both the material label and its branch.
-/
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Set Function Filter Topology Tod4
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
    [TopologicalSpace S] [ChartedSpace SpaceModel S]
    [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

private theorem actual_pure_packet_pays_forward_label_ownership_and_every_sufficiently_short_angle_recut_surjects_on_its_own_layer
    {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
    (c:edgeComponents R.sectionSet) (up:Bool)
    (ord:∀l∈c.val,l.val.point∈(if up then H.Hplus else H.Hminus)) :
    ∃ D:PhysicalReferenceForOneOriginalMark R c,
      (∃s>0,s≤D.use ∧ InjOn D.g {z|z.1.val<s}) ∧
      (∀(B:∀x∈H.outside,OriginalLocalExteriorBranchPair H.outside x)
          (W:Set (ActualS1OriginalLabel H)),IsOpen W→(∀y:↥c.val,y.val.val∈W)→
        ∃d>0,d≤D.use ∧ ∀x:↥(Ioo (0:ℝ) D.a)×↥c.val,x.1.val<d→
          originalActualExteriorCanonicalInterior H.outside B (D.g x)∈W) ∧
      ∃ δ>0,∀r:↥(Ioo (0:ℝ) D.a),r.val<δ→∀y:↥c.val,
        ∃ z:↥c.val,D.P.eval (-(D.h (r.val,z))) z=y := by
  classical
  obtain ⟨D,ch,u,V,N,ε,ep,aε,man,ps,us,vs,old,proj,graph,inside,move,signed,trace,area,price,thin,own⟩:=
    a_pure_original_component_owns_one_counted_packet_its_two_actual_spacetime_inverses_and_the_forward_separated_ownership_of_the_entire_positive_section R c up ord
  let C:=↥c.val
  letI : ChartedSpace (ℝ×ℝ) C := ch
  letI : IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ C := man
  letI : T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
  obtain ⟨l,lc⟩:=c.property
  have comp:IsCompact c.val:=by
    rw [←lc]
    exact ((H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 l).2.1
  letI : CompactSpace C:=isCompact_iff_compactSpace.mp comp
  obtain ⟨_,δ,δp,_,hlevel⟩:=
    genuine_smooth_positive_angular_recuts_on_a_compact_real_marked_level_give_one_uniform_continuous_open_collar_and_the_same_continuous_physical_boundary_values
      D.h u us.continuous (fun y=>(trace y).1) (fun y=>(trace y).2.2)
  refine ⟨D,thin,own,δ,δp,?_⟩
  intro r hr y
  let b:Unit×C→H.actualOutsideOpen:=fun _=>D.g (r,y)
  let h:Unit×C→ℝ:=fun x=>D.h (r.val,x.2)
  have hc:Continuous h:=(hlevel r.val ⟨r.property.1,hr⟩).comp continuous_snd
  have ps':Continuous (fun z:ℝ×C=>D.P.eval z.1 z.2):=ps.continuous
  have hit:Surjective (fun z:Unit×C=>(z.1,D.P.eval (-(h z)) z.2)) :=
    (H.other_end_actual_unbounded_stationary_graph_reaches_every_angle_on_its_own_orbit_and_has_the_same_physical_quotient_at_every_radius D.P ps' b h hc).2.1
  obtain ⟨z,e⟩:=hit ((),y)
  exact ⟨z.2,congrArg Prod.snd e⟩

theorem the_actual_static_original_section_without_any_double_marks_produces_its_entire_material_roster_and_global_unit_count_without_the_mixed_counting_theorem
    {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
    (noDouble:∀l:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside),
      l.point∈H.HplusClosed→l.point∈H.HminusClosed→False)
    (trueTimelike:∀x∈R.sectionSet,H.g x.val (H.T x.val) (H.T x.val)<0) :
    let Q:=OrbitSpace H.flow H.outside
    let J:=edgeComponents R.sectionSet
    Surjective (fun u:R.sectionSet=>H.actualOrbitProjection u.val) ∧
    ∃ (D:∀j:J,PhysicalReferenceForOneOriginalMark R j)
      (v:∀j,↥(Ioo (0:ℝ) (D j).a)),
       (∀j,(v j).val<(D j).use) ∧
       ∀q:Q,Subsingleton ((j:J) × actualSourceBranchFibre (D j) (v j).val q) := by
  classical
  intro Q J
  have inj:=H.a_true_acausal_set_is_injective_under_its_own_original_orbit_projection_when_its_Killing_field_is_timelike
    R.sectionSet R.acausal trueTimelike
  refine ⟨R.every_original_stationary_orbit_in_the_full_exterior_has_an_actual_point_on_this_same_smooth_cooriented_section,?_⟩
  have pure(j:J):∃up:Bool,∀l∈j.val,l.val.point∈(if up then H.Hplus else H.Hminus):=
    (every_physical_component_is_one_ordinary_sign_or_has_an_actual_double_label R j).resolve_left
      (by rintro ⟨l,_,hp,hm⟩;exact noDouble l.val hp hm)
  choose up U using pure
  choose D prelim owner hit using fun j:J=>
    actual_pure_packet_pays_forward_label_ownership_and_every_sufficiently_short_angle_recut_surjects_on_its_own_layer R j (up j) (U j)
  obtain ⟨W,wo,sep,_,_,_⟩:=
    the_real_original_marked_section_and_its_native_packets_produce_disjoint_open_label_ownership_of_all_deep_source_points_with_one_compact_projected_remainder R D
  let B:∀x∈H.outside,OriginalLocalExteriorBranchPair H.outside x:=fun x hx=>
    Classical.choice (H.original_exterior_actual_local_branch_pair_at_all_closure (subset_closure hx))
  let lab:=originalActualExteriorCanonicalInterior H.outside B
  have N(j:J) : ∃ d>0,d≤(D j).use ∧
      ∀x:↥(Ioo (0:ℝ) (D j).a)×↥j.val,x.1.val<d→lab ((D j).g x)∈W j := by
    exact owner j B (W j) (wo j).1 (fun y=>(wo j).2 _ y.property)
  choose a ap au ja using prelim
  choose b bp bu jb using N
  choose c cp jc using hit
  let w:=fun j:J=>min (a j) (min (b j) (c j))/2
  have wm(j:J):0<min (a j) (min (b j) (c j)):=lt_min (ap j) (lt_min (bp j) (cp j))
  have wp(j:J):0<w j:=half_pos (wm j)
  have wa(j:J):w j<a j:=(half_lt_self (wm j)).trans_le (min_le_left _ _)
  have wb(j:J):w j<b j:=(half_lt_self (wm j)).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have wc(j:J):w j<c j:=(half_lt_self (wm j)).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have wu(j:J):w j<(D j).use:=(wa j).trans_le (au j)
  let v:∀j:J,↥(Ioo (0:ℝ) (D j).a):=fun j=>⟨w j,wp j,(wu j).trans_le (D j).bound⟩
  refine ⟨D,v,wu,fun q=>⟨?_⟩⟩
  let recut (j:J) (z:↥(Ioo (0:ℝ) (D j).a)×↥j.val):↥(Ioo (0:ℝ) (D j).a)×↥j.val :=
    (z.1,(D j).P.eval (-((D j).h (z.1.val,z.2))) z.2)
  have lift (j:J) (x:actualSourceBranchFibre (D j) (v j).val q) :
      ∃ z:↥(Ioo (0:ℝ) (D j).a)×↥j.val,
        z.1.val<w j ∧ recut j z=x.val ∧ (D j).g z∈R.sectionSet ∧ H.actualOrbitProjection ((D j).g z)=q := by
    obtain ⟨y,hy⟩:=jc j x.val.1 (x.property.1.trans (wc j)) x.val.2
    let z:↥(Ioo (0:ℝ) (D j).a)×↥j.val:=(x.val.1,y)
    have zr:z.1.val<w j:=x.property.1
    have rz:recut j z=x.val:=Prod.ext rfl hy
    obtain ⟨ex,ep⟩:=(D j).present z (zr.trans (wu j))
    change H.actualOrbitProjection ((D j).g z)=(D j).b (recut j z) at ep
    exact ⟨z,zr,rz,ex,ep.trans ((congrArg (D j).b rz).trans x.property.2)⟩
  rintro ⟨i,x⟩ ⟨j,y⟩
  obtain ⟨z,zr,zx,zs,zq⟩:=lift i x
  obtain ⟨t,tr,ty,ts,tq⟩:=lift j y
  have same:(D i).g z=(D j).g t:=inj zs ts (zq.trans tq.symm)
  have eq:i=j:=by
    by_contra ne
    exact Set.disjoint_left.mp (sep ne) (jb i z (zr.trans (wb i)))
      (by rw [same];exact jb j t (tr.trans (wb j)))
  subst j
  have k:z=t:=ja i (zr.trans (wa i)) (tr.trans (wa i)) same
  have xy:x=y:=Subtype.ext (zx.symm.trans ((congrArg (recut i) k).trans ty))
  let pack : actualSourceBranchFibre (D i) (v i).val q → ((j:J) × actualSourceBranchFibre (D j) (v j).val q) :=
    fun w=>⟨i,w⟩
  exact congrArg pack xy

end
end EMClassification.C30RSeatEnds

#print axioms EMClassification.C30RSeatEnds.the_actual_static_original_section_without_any_double_marks_produces_its_entire_material_roster_and_global_unit_count_without_the_mixed_counting_theorem
