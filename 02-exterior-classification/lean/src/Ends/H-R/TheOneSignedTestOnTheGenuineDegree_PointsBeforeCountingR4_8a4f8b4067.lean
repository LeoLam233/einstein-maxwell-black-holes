import C30RSeatEndsTheActualWholeDeepReferenceOfEveryPhysicalMarkIsDisjointFromTheEntireRemoteOriginalEndBeforeItsSheetMultiplicityIsEverCounted
import C30RSeatEndsTheSamePhysicalSectionHasDisjointOriginalLabelledCountingRoomsOutsideOneHonestCompactQuotientRemainderBeforeCountingAnyReferenceFibreR2
import C30RSeatEndsActualFiniteCountAtEveryDeepOrbit
import TOD6_OTHER_END_ACTUAL_C30R_THE_ONE_TRUE_COORIENTED_SECTION_CONSTRUCTED_FROM_THE_ORIGINAL_MARKED_CUT_HAS_PROPER_SIGNED_DEGREE_ONE_ON_THE_ENTIRE_ACTUAL_STATIONARY_QUOTIENT_IN_ITS_OWN_PHYSICAL_VOLUME_R5
import TOD6_OTHER_END_ACTUAL_C30R_EVERY_ORIGINAL_STATIONARY_ORBIT_IN_THE_ENTIRE_OUTER_COMMUNICATION_DOMAIN_INTERSECTS_THE_SAME_DISTINGUISHED_SMOOTH_ACAUSAL_SECTION_FROM_THE_ORIGINAL_CUT_BY_THE_SIGNED_DEGREE_AT_ITS_OWN_TARGET_TEST_R2

open Set Filter Function Topology Metric MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 Tod3.RestHarmonic Tod3.SpinClifford
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

private theorem signed_scalar_vanishes_off_the_physically_localized_test
    {X Q:Type*}[TopologicalSpace X][Nonempty X][MeasurableSpace X][TopologicalSpace Q]
    (A:ActualSpatialMetricAtlas X)(π:X→Q)(e:OpenPartialHomeomorph Q SpaceModel)
    (f:SpaceModel→ℝ)(K:Set SpaceModel)(off:∀z∉K,f z=0):
    ∀p:X,π p∉e.symm '' K→actualOriginalProjectionLocalSignedScalar A π e f p=0:=by
  intro p hp
  by_cases v:π p∈e.source
  · have nk:e (π p)∉K:=fun h=>hp ⟨e (π p),h,e.left_inv v⟩
    have vr:actualOriginalProjectionWriting A (e∘π) p (A.chart p p)=e (π p):=by
      change e (π ((A.chart p).symm (A.chart p p)))=e (π p)
      rw [(A.chart p).left_inv (A.memSource p)]
    have vv:p∈π⁻¹' e.source:=v
    simp only [actualOriginalProjectionLocalSignedScalar,indicator_of_mem vv,actualOriginalProjectionGlobalSignedScalar,
      actualOriginalSignedPiolaScalar,vr,off _ nk,mul_zero,zero_div]
  · have vv:p∉π⁻¹' e.source:=v
    simp only [actualOriginalProjectionLocalSignedScalar,indicator_of_notMem vv,Pi.zero_apply]

/-- A common target neighbourhood for the finite inverse sheets at q.
The domain here is the *old zero-time reference*, not the height recut.
All branches cover W and on W exhaust the old truncated reference. -/
def HasNativeInverseReadersInside {H:ClassificationInput (M:=M) (S:=S)}
    {R:OriginalC30RSignedDegreeSection H}{i:edgeComponents R.sectionSet}
    (D:PhysicalReferenceForOneOriginalMark R i)(r:ℝ)
    (q:OrbitSpace H.flow H.outside)(W:Set (OrbitSpace H.flow H.outside))
    (Z:actualSourceBranchFibre D r q→Set (↥(Ioo (0:ℝ) D.a)×↥i.val)):Prop:=
    let X:=↥(Ioo (0:ℝ) D.a)×↥i.val;let B:=actualSourceBranchFibre D r q
    Finite B ∧ ∃(A:B→OpenPartialHomeomorph X (OrbitSpace H.flow H.outside))(U:B→Set X),
      Pairwise (fun j k=>Disjoint (U j) (U k)) ∧
      (∀j:B,IsOpen (U j) ∧ j.val∈U j ∧ U j⊆(A j).source ∧ U j⊆{z:X|z.1.val<r} ∧
       EqOn D.b (A j) (U j) ∧ W⊆(A j).target ∧ MapsTo (A j).symm W (U j) ∧ U j ⊆ Z j) ∧
      ∀z:X,z.1.val<r→D.b z∈W→∃j:B,z∈U j

private theorem smaller_inverse_read {H:ClassificationInput (M:=M) (S:=S)}
    {R:OriginalC30RSignedDegreeSection H}{c:edgeComponents R.sectionSet}
    (D:PhysicalReferenceForOneOriginalMark R c)(r:ℝ)(q:OrbitSpace H.flow H.outside)
    {U V:Set (OrbitSpace H.flow H.outside)}
    {Z:actualSourceBranchFibre D r q→Set (↥(Ioo (0:ℝ) D.a)×↥c.val)}
    (incl:U⊆V)(good:HasNativeInverseReadersInside D r q V Z):
    HasNativeInverseReadersInside D r q U Z:=by
  obtain ⟨fin,A,S,ap,room,all⟩:=good
  refine ⟨fin,A,S,ap,?_,fun z deep hp=>all z deep (incl hp)⟩
  intro j
  obtain ⟨a,b,c,d,e,f,g,t⟩:=room j
  exact ⟨a,b,c,d,e,incl.trans f,(fun z h=>g (incl h)),t⟩

/-- One physical bump, normalized by the degree of the actual cooriented
section, serves every inverse sheet of every inner component simultaneously.
Its support lies strictly inside the common rooms, away from the true
unserved core and the *whole* original AF source. Every old S₁ preimage of
this support is seen by its own separated source label, at the selected
depth. The chart-integration proof of positive mass per branch can thus
use this very bump, rather than assume a second normalization. Each fibre point can name any one of its own true open
radius-angle windows before this common test is selected, and each
disjoint inverse source then lies in that prescribed window. -/
theorem on_the_actual_signed_section_has_one_normalized_test_inside_all_specified_material_angular_windows_of_every_old_inverse_branch_with_all_contributing_source_points_owned_by_their_original_components
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    (D:∀c:edgeComponents R.sectionSet,PhysicalReferenceForOneOriginalMark R c)
    (v:∀c,↥(Ioo (0:ℝ) (D c).a))(small:∀c,(v c).val<(D c).use):
    let Q:=OrbitSpace H.flow H.outside;let E:=edgeComponents R.sectionSet;let X:=R.sectionSet
    let π:X→Q:=fun z=>H.actualOrbitProjection z.val
    let rem:=(Subtype.val:H.outside→M) ⁻¹' endTail H.selectedEnd.ι R.R
    letI:Nonempty X:=⟨⟨R.nonempty.choose,R.nonempty.choose_spec⟩⟩
    ∃(A:ActualSpatialMetricAtlas X)(charts:Set (OpenPartialHomeomorph Q SpaceModel))
      (O:E→Set X)(K₀:Set Q),
    IsCompact K₀ ∧ (∀i,IsOpen (O i)) ∧ Pairwise (fun i j=>Disjoint (O i) (O j)) ∧
    (∀i y,(D i).b (v i,y)∈K₀) ∧
    ∀q:Q,q∉K₀→q∉H.actualOrbitProjection '' rem→
    ∀windows:∀i:E,actualSourceBranchFibre (D i) (v i).val q → Set (↥(Ioo (0:ℝ) (D i).a)×↥i.val),
    (∀i j, IsOpen (windows i j) ∧ j.val∈windows i j)→
    ∃(e:OpenPartialHomeomorph Q SpaceModel)(W:Set Q)(f:SpaceModel→ℝ)(K:Set SpaceModel),
      e∈charts ∧ q∈e.source ∧ q∈W ∧ IsOpen W ∧
      (∀i,HasNativeInverseReadersInside (D i) (v i).val q W (windows i)) ∧
      ContDiff ℝ ∞ f ∧ IsCompact K ∧ K⊆e.target ∧ (∀z∉K,f z=0) ∧
      (∀z,0≤f z) ∧ 0<f (e q) ∧ (∫z,f z)=1 ∧
      let L:=e.symm '' K;let F:=actualOriginalProjectionLocalSignedScalar A π e f
      L⊆W ∧ (∀p,π p∉L→F p=0) ∧ (∫p,F p ∂A.volume)=1 ∧
      Disjoint (π '' {p | ∀i,p∉O i}) L ∧
      ∀p:X,π p∈W→∃i,p∈O i ∧ ∃z,z.1.val<(v i).val ∧ z.1.val<(D i).use ∧ (D i).g z=p.val:=by
  classical
  intro Q E X π rem
  letI:Nonempty X:=⟨⟨R.nonempty.choose,R.nonempty.choose_spec⟩⟩
  letI:T2Space Q:=H.actualOutsideOrbitT2
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  letI:LocallyCompactSpace Q:=ChartedSpace.locallyCompactSpace (H:=SpaceModel) _
  have comps:=H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed
  letI:Finite E:=comps.1.to_subtype
  obtain ⟨B,A,ε,charts,_,_,_,_,_,_,ecov,_,degree⟩:=R.the_same_original_physical_section_has_local_signed_degree_one_against_all_compact_top_tests_in_every_true_positively_oriented_orbit_room_with_identical_source_and_target_spacetime_orientations_and_all_smooth_raw_projection_readers
  let lift:=fun x:M=>fun hx:x∈H.outside=>Classical.choice (H.original_exterior_actual_local_branch_pair_at_all_closure (subset_closure hx))
  let ι:=originalActualExteriorCanonicalInterior H.outside lift
  obtain ⟨Z,_,_,Zo,Zap,owned⟩:=the_real_original_marked_section_and_its_native_packets_produce_disjoint_open_label_ownership_of_all_deep_source_points_with_one_compact_projected_remainder R D
  let O:=fun i:E=>(fun x:X=>ι x.val) ⁻¹' Z i
  let rim:=fun i:E=>range (fun y:↥i.val=>(D i).b (v i,y))
  have cp(i:E):IsCompact (rim i):=by
    obtain ⟨l,cl⟩:=i.property
    letI:CompactSpace ↥i.val:=isCompact_iff_compactSpace.mp (cl ▸ (comps.2.1 l).2.1)
    exact isCompact_range ((D i).continuous.comp (continuous_const.prodMk continuous_id))
  obtain ⟨R',larger,acl,_,_⟩:=the_same_genuine_source_packet_and_its_separated_mark_exclude_the_entire_closed_remote_end_from_all_sufficiently_deep_reference_points_without_a_degree_or_uniform_height_hypothesis R
  let AF:=H.actualTailQuotient '' {u:H.FarLabel|R'≤‖u.val‖}
  have ar:AF⊆H.actualOrbitProjection '' rem:=by
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨(H.actualTailCut u).val,⟨u.val,larger.trans_le hu,(H.actualTailCut_val u).symm⟩,rfl⟩
  let ann:=closedBall (0:SpaceModel) R' ∩ {x:SpaceModel | R.R≤‖x‖}
  have ac:IsCompact ann := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  letI:CompactSpace ann:=isCompact_iff_compactSpace.mp ac
  let A₀:=fun u:ann=>(⟨u.val,R.radius.trans_le u.property.2⟩: H.FarLabel)
  let T:=range (H.actualTailQuotient∘A₀)
  have tc:IsCompact T:=isCompact_range (H.actualTailQuotient_openEmbedding.continuous.comp (continuous_subtype_val.subtype_mk _))
  have fa:H.actualOrbitProjection '' rem⊆T∪AF:=by
    rintro _ ⟨p,⟨x,hx,eq⟩,rfl⟩
    let u:H.FarLabel:=⟨x,R.radius.trans hx⟩
    have own:H.actualTailQuotient u=H.actualOrbitProjection p:=
      congrArg H.actualOrbitProjection (Subtype.ext ((H.actualTailCut_val u).trans eq))
    by_cases big:R'≤‖x‖
    · exact Or.inr ⟨u,big,own⟩
    · exact Or.inl ⟨⟨x,by simpa only [Metric.mem_closedBall,dist_zero_right] using (le_of_lt (lt_of_not_ge big)),(show R.R≤‖x‖ from le_of_lt hx)⟩,own⟩
  obtain ⟨_,_,K₀,kc,contains,_,served⟩:=owned (fun i=>(v i).val) (fun i=>(v i).property.1) (T ∪ ⋃i,rim i) (tc.union (isCompact_iUnion cp))
  have pr(i:E)(y:↥i.val):(D i).b (v i,y)∈K₀:=contains (Or.inr (mem_iUnion.mpr ⟨i,mem_range_self y⟩))
  refine ⟨A,charts,O,K₀,kc,Zo,Zap,pr,?_⟩
  intro q qk qf windows wok
  let usable:=(K₀∪AF)ᶜ
  have uo:IsOpen usable:=(kc.isClosed.union acl).isOpen_compl
  have qu:q∈usable:=fun h=>h.elim qk (fun z=>qf (ar z))
  obtain ⟨K₁,comp,nb⟩:=exists_compact_mem_nhds q
  obtain ⟨K₂,nb',cl,ins⟩:=exists_mem_nhds_isClosed_subset (uo.mem_nhds qu)
  let J:=K₁∩K₂
  have jn:J∈𝓝 q:=inter_mem nb nb'
  have jc:IsCompact J:=comp.inter_right cl
  have valid:J⊆usable:=fun _ h=>ins h.2
  let V:=interior J
  have vq:q∈V:=mem_interior_iff_mem_nhds.mpr jn
  have localRooms(i:E):∃W:Set Q,IsOpen W ∧ q∈W ∧ W⊆V ∧ HasNativeInverseReadersInside (D i) (v i).val q W (windows i):=by
    have avoid(y:↥i.val):(D i).b (v i,y)∉J:=fun j=>valid j (Or.inl (pr i y))
    obtain ⟨fin,W,wo,wq,wv,G,U,ap,rm,all⟩:=all_inverse_points_of_a_native_original_reference_over_a_deep_orbit_are_finite_and_its_only_sheets_over_one_common_neighbourhood
      (D i) (v i) (small i) q V J isOpen_interior vq interior_subset jc avoid
    let F:=actualSourceBranchFibre (D i) (v i).val q
    letI : Finite F := fin.to_subtype
    let near := fun j:F => (G j).target ∩ (G j).symm ⁻¹' windows i j
    have op(j:F) : IsOpen (near j) :=
      (G j).symm.continuousOn.isOpen_inter_preimage (G j).open_target (wok i j).1
    have center(j:F) : q∈near j := by
      obtain ⟨_,jp,sp,_,eq,wt,_,_⟩:=rm j
      have aq : G j j.val=q := (eq jp).symm.trans j.property.2
      have back : (G j).symm q=j.val := (congrArg (G j).symm aq).symm.trans ((G j).left_inv (sp jp))
      exact ⟨wt wq,Eq.mpr (congrArg (fun u => u∈windows i j) back) (wok i j).2⟩
    let W₁:=W ∩ ⋂j:F,near j
    let U₁:=fun j:F=>U j ∩ windows i j
    have pruned : HasNativeInverseReadersInside (D i) (v i).val q W₁ (windows i) := by
      refine ⟨inferInstance,G,U₁,?_,?_,?_⟩
      · intro j k h
        exact (ap h).mono inter_subset_left inter_subset_left
      · intro j
        obtain ⟨o,jp,src,depth,eq,t,rw',_⟩:=rm j
        refine ⟨o.inter (wok i j).1,⟨jp,(wok i j).2⟩,inter_subset_left.trans src,
          inter_subset_left.trans depth,(fun z hz=>eq hz.1),(fun z hz=>t hz.1),?_,inter_subset_right⟩
        intro z hz
        exact ⟨rw' hz.1,(mem_iInter.mp hz.2 j).2⟩
      · intro z hz hit
        have zin : z∈⋃j,U j := Eq.mp (congrArg (fun C => z∈C) all) ⟨hz,hit.1⟩
        obtain ⟨j, uj⟩ := mem_iUnion.mp zin
        obtain ⟨_,_,src,_,eq,_,_,_⟩:=rm j
        have back : (G j).symm ((D i).b z)=z := by rw [eq uj,(G j).left_inv (src uj)]
        exact ⟨j,uj,Eq.mp (congrArg (fun t => t∈windows i j) back) (mem_iInter.mp hit.2 j).2⟩
    exact ⟨W₁,wo.inter (isOpen_iInter_of_finite op),⟨wq,mem_iInter.mpr center⟩,
      inter_subset_left.trans wv,pruned⟩
  choose Ws wopen wq wV wr using localRooms
  let W:=V∩⋂i,Ws i
  have wo:IsOpen W:=isOpen_interior.inter (isOpen_iInter_of_finite wopen)
  have qw:q∈W:=⟨vq,mem_iInter.mpr wq⟩
  have good:W⊆usable:=fun _ h=>valid (interior_subset h.1)
  have actual(p:X)(pw:π p∈W):∃i,p∈O i ∧ ∃z,z.1.val<(v i).val ∧ z.1.val<(D i).use ∧ (D i).g z=p.val:=by
    have no:=good pw
    have notK:π p∉K₀:=fun h=>no (Or.inl h)
    rcases served p.val p.property notK with old|⟨i,mat,owner⟩
    · rcases fa ⟨p.val,old,rfl⟩ with k|end'
      · exact (notK (contains (Or.inl k))).elim
      · exact (no (Or.inr end')).elim
    · obtain ⟨z,sz,eq⟩:=mat
      exact ⟨i,owner,z,sz.1,sz.2,eq⟩
  obtain ⟨e,ee,qe⟩:=ecov q
  obtain ⟨U,ou,eq,Ue,normalize⟩:=degree q e ee qe
  let W':=U∩(e.target∩e.symm ⁻¹' W)
  have ox:IsOpen W':=ou.inter (e.symm.continuousOn.isOpen_inter_preimage e.open_target wo)
  have center:e q∈W':=⟨eq,e.map_source qe,Eq.mpr (congrArg (fun z => z∈W) (e.left_inv qe)) qw⟩
  obtain ⟨f,K,fs,compact,inside,off,pos,hit,unit⟩:=originalEnd_a_normalized_compact_top_test_with_unit_integral_exists_in_every_actual_open_spatial_room W' ox (e q) center
  have sub:e.symm '' K⊆W:=by rintro _ ⟨z,h,rfl⟩;exact (inside h).2.2
  refine ⟨e,W,f,K,ee,qe,qw,wo,fun i=>smaller_inverse_read (D i) _ q (fun _ h=>mem_iInter.mp h.2 i) (wr i),fs,compact,
    fun x h=>Ue (inside h).1,off,pos,hit,unit,sub,signed_scalar_vanishes_off_the_physically_localized_test _ _ _ _ _ off,?_,?_,actual⟩
  · exact (normalize f K fs compact (fun _ h=>(inside h).1) off).trans unit
  · apply disjoint_left.mpr
    rintro _ ⟨p,no,rfl⟩ armed
    obtain ⟨i,h, _⟩:=actual p (sub armed)
    exact no i h
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.on_the_actual_signed_section_has_one_normalized_test_inside_all_specified_material_angular_windows_of_every_old_inverse_branch_with_all_contributing_source_points_owned_by_their_original_components
