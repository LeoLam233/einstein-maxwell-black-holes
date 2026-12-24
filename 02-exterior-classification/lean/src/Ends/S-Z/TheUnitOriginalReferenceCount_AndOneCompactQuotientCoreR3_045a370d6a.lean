import C30RSeatEndsTheActualWholeDeepReferenceOfEveryPhysicalMarkIsDisjointFromTheEntireRemoteOriginalEndBeforeItsSheetMultiplicityIsEverCounted
import C30RSeatEndsActualFiniteCountAtEveryDeepOrbit
import Mathlib.Topology.IsLocalHomeomorph
open Set Filter Function Metric Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M]
  [SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- A finite test only excludes the compact annulus between two original
ADM radii. Its open unbounded component was separated on the actual
physical section, not discarded as though it were compact. -/
private theorem remote_annulus {H:ClassificationInput (M:=M) (S:=S)}
    (R:OriginalC30RSignedDegreeSection H)(l:ℝ)(large:R.R<l):
    let remote:=(Subtype.val:H.outside→M) ⁻¹' endTail H.selectedEnd.ι R.R
    ∃B:Set (OrbitSpace H.flow H.outside),IsCompact B ∧
      H.actualOrbitProjection '' remote ⊆ B ∪ H.actualTailQuotient '' {u:H.FarLabel | l<‖u.val‖}:=by
  intro remote
  let ring:=closedBall (0:SpaceModel) l ∩ {x:SpaceModel | R.R≤‖x‖}
  have compact:IsCompact ring := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  letI :CompactSpace ring:=isCompact_iff_compactSpace.mp compact
  let f:ring→H.FarLabel:=fun u=>⟨u.val,R.radius.trans_le u.property.2⟩
  have fc:Continuous f:=continuous_subtype_val.subtype_mk _
  refine ⟨range (H.actualTailQuotient∘f),isCompact_range (H.actualTailQuotient_openEmbedding.continuous.comp fc),?_⟩
  rintro _ ⟨p,⟨x,hx,eq⟩,rfl⟩
  let y:H.FarLabel:=⟨x,R.radius.trans hx⟩
  have same:H.actualTailQuotient y=H.actualOrbitProjection p:=
    congrArg H.actualOrbitProjection (Subtype.ext ((H.actualTailCut_val y).trans eq))
  by_cases far:l<‖x‖
  · exact Or.inr ⟨y,far,same⟩
  · have lower:x∈closedBall (0:SpaceModel) l:=by
      simpa only [Metric.mem_closedBall,dist_zero_right] using le_of_not_gt far
    have smallx : R.R < ‖x‖ := hx
    exact Or.inl ⟨⟨x,lower,smallx.le⟩,same⟩

/-- Isolate the actual zero-time parameter point, after the count has shown
that it is the unique one. The inverse sends the written radius and angle
back to the *original* b. The radius-dependent recut is not inverted. -/
private theorem reference_chart
    {H:ClassificationInput (M:=M) (S:=S)}{R:OriginalC30RSignedDegreeSection H}
    {c:edgeComponents R.sectionSet}(D:PhysicalReferenceForOneOriginalMark R c)(t:ℝ)(tp:0<t)(ta:t<D.a)
    (one:InjOn D.b {z | z.1.val<t}):
    ∃e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×↥c.val),
       e.source=D.b '' {z | z.1.val<t} ∧ e.target=Ioo (0:ℝ) t ×ˢ univ ∧
       ∀r:↥(Ioo (0:ℝ) D.a),r.val<t→∀y:↥c.val,e.symm (r.val,y)=D.b (r,y) := by
  classical
  let X:=↥(Ioo (0:ℝ) D.a)×↥c.val
  let U:Set X:={z| z.1.val<t}
  have op:IsOpen U:=isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const
  obtain ⟨p,comp⟩:=c.property
  letI :Nonempty U:=⟨⟨(⟨t/2,half_pos tp,(half_lt_self tp).trans ta⟩,⟨p,comp ▸ mem_connectedComponent⟩),half_lt_self tp⟩⟩
  let w:=fun u:U=>(u.val.1.val,u.val.2)
  let f:=fun u:U=>D.b u.val
  have loc:IsLocalHomeomorph D.b:=by
    intro x
    obtain ⟨a,ax,_,same⟩:=D.native x
    exact ⟨a,ax,funext (fun u=>(same u).symm)⟩
  have emb:Topology.IsOpenEmbedding f:=.of_continuous_injective_isOpenMap
      (D.continuous.comp continuous_subtype_val)
      (fun u v eq=>Subtype.ext (one u.property v.property eq))
      (loc.isOpenMap.comp op.isOpenMap_subtype_val)
  have co:Topology.IsOpenEmbedding (fun z:X=>(z.1.val,z.2)) :=
    (isOpen_Ioo.isOpenEmbedding_subtypeVal).prodMap (Topology.IsOpenEmbedding.id)
  have we:Topology.IsOpenEmbedding w:=co.comp op.isOpenEmbedding_subtypeVal
  let A:=emb.toOpenPartialHomeomorph f
  let T:=we.toOpenPartialHomeomorph w
  let C:=A.symm.trans T
  have As : A.source=univ := emb.toOpenPartialHomeomorph_source f
  have At : A.target=range f := emb.toOpenPartialHomeomorph_target f
  have Ts : T.source=univ := we.toOpenPartialHomeomorph_source w
  have Tt : T.target=range w := we.toOpenPartialHomeomorph_target w
  have src:C.source=range f:=by
    ext u
    change (u ∈ A.target ∧ A.symm u ∈ T.source) ↔ u ∈ range f
    rw [At,Ts];simp
  have dst:C.target=range w:=by
    ext u
    change (u ∈ T.target ∧ T.symm u ∈ A.source) ↔ u ∈ range w
    rw [Tt,As];simp
  refine ⟨C,src.trans ?_,dst.trans ?_,?_⟩
  · ext q;constructor
    · rintro ⟨u,rfl⟩;exact ⟨u.val,u.property,rfl⟩
    · rintro ⟨z,hz,rfl⟩;exact ⟨⟨z,hz⟩,rfl⟩
  · ext z;constructor
    · rintro ⟨u,rfl⟩;exact ⟨⟨u.val.1.property.1,u.property⟩,mem_univ _⟩
    · intro hz
      exact ⟨⟨(⟨z.1,hz.1.1,hz.1.2.trans ta⟩,z.2),hz.1.2⟩,rfl⟩
  · intro r hr y
    let u:U:=⟨(r,y),hr⟩
    have su:u∈T.source:=mem_univ _
    change f (T.symm (T u))=f u
    rw [T.left_inv su]

/-- On the original orbit space the one-point count of every actual deep
zero-time fibre produces the physical end charts, not just local
multiplicities. Their inverse is b_i at the very same radius and angular
label. The outer end is distinguished using the marked ADM tail. -/
theorem the_unit_actual_deep_reference_count_on_the_original_orbit_space_produces_disjoint_open_product_charts_with_the_old_material_inverse_and_one_compact_remaining_core
    {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
    (onto:Surjective (fun p:R.sectionSet=>H.actualOrbitProjection p.val))
    (D:∀c:edgeComponents R.sectionSet,PhysicalReferenceForOneOriginalMark R c)
    (v:∀c,↥(Ioo (0:ℝ) (D c).a))(usable:∀c,(v c).val<(D c).use)
    (K:Set (OrbitSpace H.flow H.outside))(compact:IsCompact K):
    let remote:=(Subtype.val:H.outside→M) ⁻¹' endTail H.selectedEnd.ι R.R
    (∀q,q∉K→q∉H.actualOrbitProjection '' remote→
      Subsingleton ((i:edgeComponents R.sectionSet) × actualSourceBranchFibre (D i) (v i).val q)) →
      ∃r>R.R,∃t:edgeComponents R.sectionSet→ℝ,
      ∃e:∀c:edgeComponents R.sectionSet,OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×↥c.val),
       (∀c,t c∈Ioo (0:ℝ) (v c).val ∧ (e c).source=(D c).b '' {z | z.1.val<t c} ∧
         (e c).target=Ioo (0:ℝ) (t c) ×ˢ univ ∧
         ∀s:↥(Ioo (0:ℝ) (D c).a),s.val<t c→∀y,(e c).symm (s.val,y)=(D c).b (s,y)) ∧
       Pairwise (fun i j=>Disjoint (e i).source (e j).source) ∧
       (∀i,Disjoint (e i).source (H.actualTailQuotient '' {u:H.FarLabel | r ≤ ‖u.val‖})) ∧
       IsCompact (H.actualTailQuotient '' {u:H.FarLabel | r < ‖u.val‖} ∪ ⋃i,(e i).source)ᶜ:=by
  classical
  intro remote unique
  obtain ⟨r,rr,ca,vo,fine⟩:=the_same_genuine_source_packet_and_its_separated_mark_exclude_the_entire_closed_remote_end_from_all_sufficiently_deep_reference_points_without_a_degree_or_uniform_height_hypothesis R
  obtain ⟨ring,rc,ann⟩:=remote_annulus R r rr
  have compK:=compact.union rc
  choose s hs miss using fun i=>(D i).escape (K∪ring) compK
  choose a ha off using fun i=>fine i (D i)
  let m:=fun i=>min (v i).val (min (s i) (a i))
  let t:=fun i=>m i/2
  have mp(i):0<m i:=lt_min (v i).property.1 (lt_min (hs i).1 (ha i).1)
  have pos(i):0<t i:=half_pos (mp i)
  have below(i):t i<(v i).val ∧ t i<s i ∧ t i<a i:=
    ⟨(half_lt_self (mp i)).trans_le (min_le_left _ _),
      (half_lt_self (mp i)).trans_le ((min_le_right _ _).trans (min_le_left _ _)),
      (half_lt_self (mp i)).trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have clean(i)(x:↥(Ioo (0:ℝ) (D i).a)×↥i.val)(hx:x.1.val<t i):
      (D i).b x∉K ∧ (D i).b x∉H.actualOrbitProjection '' remote ∧
        (D i).b x∉H.actualTailQuotient '' {u:H.FarLabel | r ≤ ‖u.val‖}:=by
    have nk:=miss i x.1 (hx.trans (below i).2.1) x.2
    have nA:=off i x.1 (hx.trans (below i).2.2) x.2
    refine ⟨fun h=>nk (Or.inl h),?_,nA⟩
    intro h
    rcases ann h with an|⟨y,hy,eq⟩
    · exact nk (Or.inr an)
    · change r<‖y.val‖ at hy
      exact nA ⟨y,hy.le,eq⟩
  have different(i j)(x:↥(Ioo (0:ℝ) (D i).a)×↥i.val)(y:↥(Ioo (0:ℝ) (D j).a)×↥j.val)
      (hx:x.1.val<t i)(hy:y.1.val<t j)(h:(D i).b x=(D j).b y):
      (⟨i,⟨x,hx.trans (below i).1,rfl⟩⟩:(c:edgeComponents R.sectionSet)×actualSourceBranchFibre (D c) (v c).val ((D i).b x)) =
        ⟨j,⟨y,hy.trans (below j).1,h.symm⟩⟩:=
    (unique _ (clean i x hx).1 (clean i x hx).2.1).elim _ _
  have each(i):InjOn (D i).b {z| z.1.val<t i}:=by
    intro x hx y hy h
    have z:=different i i x y hx hy h
    exact congrArg Subtype.val (eq_of_heq (Sigma.mk.inj z).2)
  choose e es et ea using fun i=>reference_chart (D i) (t i) (pos i)
    ((below i).1.trans (v i).property.2) (each i)
  refine ⟨r,rr,t,e,fun i=>⟨⟨pos i,(below i).1⟩,es i,et i,ea i⟩,?_,?_,?_⟩
  · intro i j ne
    rw [es i,es j]
    apply disjoint_left.mpr
    rintro q ⟨x,hx,ex⟩ ⟨y,hy,ey⟩
    exact ne (congrArg Sigma.fst (different i j x y hx hy (ex.trans ey.symm)))
  · intro i
    rw [es i];apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ h
    exact (clean i x hx).2.2 h
  · let served:=fun i=>(D i).g '' {z| z.1.val<t i ∧ z.1.val<(D i).use}
    have cv(l:edgeOf R.sectionSet):∀ᶠ k:ActualS1OriginalLabel H in 𝓝 l.val,
        ∀p:H.outside,k.point=p.val→p∈R.sectionSet→∃i,p∈served i:=by
      let i:edgeComponents R.sectionSet:=⟨connectedComponent l,l,rfl⟩
      let y:↥i.val:=⟨l,mem_connectedComponent⟩
      filter_upwards [(D i).labelCoverage y (t i) (pos i)] with k paid
      intro p point sp
      obtain ⟨z,small,active,equal⟩:=paid p point sp
      exact ⟨i,z,⟨small,active⟩,equal⟩
    obtain ⟨L,lc,_,_,cover⟩:=(the_true_separated_compact_remainder_of_the_one_original_section_and_local_positive_source_coverage_of_its_marks_produce_a_genuine_quotient_compact_core_for_counting R served cv ring rc).2.2
    have top:=vo.union (isOpen_iUnion (fun i=>(e i).open_source))
    apply (lc.union rc).of_isClosed_subset top.isClosed_compl
    intro q no
    by_contra h
    obtain ⟨p,pp⟩:=onto q
    rcases cover p.val p.property (by rw [show H.actualOrbitProjection p.val=q from pp];exact fun z=>h (Or.inl z)) with rem|⟨i,z,sz,eq⟩
    · rcases ann ⟨p.val,rem,pp⟩ with rim|out
      · exact h (Or.inr rim)
      · exact no (Or.inl out)
    · apply no
      right
      apply mem_iUnion.mpr
      refine ⟨i,?_⟩
      rw [es i]
      refine ⟨(z.1,(D i).P.eval (-((D i).h (z.1.val,z.2))) z.2),sz.1,?_⟩
      exact ((D i).present z sz.2).2.symm.trans ((congrArg H.actualOrbitProjection eq).trans pp)

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_unit_actual_deep_reference_count_on_the_original_orbit_space_produces_disjoint_open_product_charts_with_the_old_material_inverse_and_one_compact_remaining_core
