import C30RSeatEndsTheActualUnitBumpItsDisjointOriginalBranchReadersAndThePhysicalSignOfEveryFrozenReferenceAreAllRegisteredInTheSameOrientedAtlasesR2
import C30RSeatEndsTheActualWholeDeepReferenceOfEveryPhysicalMarkIsDisjointFromTheEntireRemoteOriginalEndBeforeItsSheetMultiplicityIsEverCounted
import C30RSeatEndsTheGlobalSignedOneAndEveryActualFrozenReferenceSignUseOneAndTheSameOriginalSectionAndReceivingAtlasR3
import C30RSeatEndsTheOneSignedTestOnTheGenuineDegreeSectionCanBePutSimultaneouslyInsideEveryActualInverseBranchWindowAndOutsideAllUnservedOriginalPointsBeforeCountingR4
open Set Filter Function Topology Metric MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 Tod3.RestHarmonic Tod3.SpinClifford Tod3.ChartCovariance Tod3.StationaryRicci
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]


private theorem registered_original_closed_ADM_annulus {H:ClassificationInput (M:=M) (S:=S)}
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


/-- The normalized test, its actual integral and the whole support in S₁
are measured using the very same chosen component roster. At a deep b-point
the compact part and the original unbounded ADM tail are both excluded.
Every contributing point belongs to one and only one material label and
has a true g-source in its assigned component. -/
def OriginalWholeStokesSupportOnItsMarkedPhysicalRoster
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 (D:∀c:edgeComponents R.sectionSet,PhysicalReferenceForOneOriginalMark R c):Prop:=
 let Q:=OrbitSpace H.flow H.outside;let E:=edgeComponents R.sectionSet;let X:=R.sectionSet
 let π:=fun x:X=>H.actualOrbitProjection x.val
 let rem:=(Subtype.val:H.outside→M) ⁻¹' endTail H.selectedEnd.ι R.R
 letI :Nonempty X:=⟨⟨R.nonempty.choose,R.nonempty.choose_spec⟩⟩
 ∀(v:∀i:E,↥(Ioo (0:ℝ) (D i).a)),(∀i,(v i).val<(D i).use)→
 ∃(A:ActualSpatialMetricAtlas X)(O:E→Set X)(K₀:Set Q)(δ:E→ℝ),
   IsCompact K₀ ∧ (∀i,IsOpen (O i)) ∧ Pairwise (fun i j=>Disjoint (O i) (O j)) ∧
   (∀i,δ i∈Ioo (0:ℝ) (v i).val) ∧
   (∀i (s:↥(Ioo (0:ℝ) (D i).a)) y,s.val<δ i→(D i).b (s,y)∉K₀ ∧ (D i).b (s,y)∉H.actualOrbitProjection '' rem) ∧
   ∀q:Q,q∉K₀→q∉H.actualOrbitProjection '' rem→
    ∀windows:∀i:E,actualSourceBranchFibre (D i) (v i).val q→Set (↥(Ioo (0:ℝ) (D i).a)×↥i.val),
    (∀i j,IsOpen (windows i j) ∧ j.val∈windows i j)→
    ∃(e:OpenPartialHomeomorph Q SpaceModel)(W:Set Q)(f:SpaceModel→ℝ)(K:Set SpaceModel),
      q∈e.source ∧ q∈W ∧ IsOpen W ∧
      (∀i,HasNativeInverseReadersInside (D i) (v i).val q W (windows i)) ∧
      ContDiff ℝ ∞ f ∧ IsCompact K ∧ K⊆e.target ∧ (∀z∉K,f z=0) ∧
      (∀z,0≤f z) ∧ 0<f (e q) ∧ (∫z,f z)=1 ∧
      let L:=e.symm '' K;let F:=actualOriginalProjectionLocalSignedScalar A π e f
      L⊆W ∧ (∀p,π p∉L→F p=0) ∧ (∫p,F p ∂A.volume)=1 ∧
      Disjoint (π '' {p | ∀i,p∉O i}) L ∧
      ∀p:X,π p∈W→ ∃! i:E,p∈O i ∧ ∃z:↥(Ioo (0:ℝ) (D i).a)×↥i.val,
        z.1.val<(v i).val ∧ z.1.val<(D i).use ∧ (D i).g z=p.val

theorem the_same_physical_source_roster_places_the_entire_true_Stokes_test_support_at_arbitrarily_deep_real_material_points_of_every_label_and_owns_each_contributing_point_exactly_once_as_a_label
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 (D:∀c:edgeComponents R.sectionSet,PhysicalReferenceForOneOriginalMark R c):
 OriginalWholeStokesSupportOnItsMarkedPhysicalRoster R D:=by
 classical
 unfold OriginalWholeStokesSupportOnItsMarkedPhysicalRoster
 intro Q E X π rem v small
 letI :Nonempty X:=⟨⟨R.nonempty.choose,R.nonempty.choose_spec⟩⟩
 letI :ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
 obtain ⟨B,A,charts,O,K₀,kc,org,dis,ring0,ori,sign,rooms⟩:=
   the_actual_unit_bump_its_disjoint_original_branch_readers_and_the_physical_sign_of_every_frozen_reference_are_all_registered_in_one_and_the_same_pair_of_oriented_atlases R D v small
 obtain ⟨l,lr,_,_,hfar⟩:=the_same_genuine_source_packet_and_its_separated_mark_exclude_the_entire_closed_remote_end_from_all_sufficiently_deep_reference_points_without_a_degree_or_uniform_height_hypothesis R
 obtain ⟨ring,rc,ann⟩:=registered_original_closed_ADM_annulus R l lr
 choose s hs avoid using fun i=>(D i).escape (K₀∪ring) (kc.union rc)
 choose a ha off using fun i=>hfar i (D i)
 let d:=fun i:E=>(min (v i).val (min (s i) (a i)))/2
 have ds(i:E):d i>0 ∧ d i<(v i).val ∧ d i<s i ∧ d i<a i:=by
   have pp:0<min (v i).val (min (s i) (a i)):=lt_min (v i).property.1 (lt_min (hs i).1 (ha i).1)
   exact ⟨half_pos pp,(half_lt_self pp).trans_le (min_le_left _ _),(half_lt_self pp).trans_le ((min_le_right _ _).trans (min_le_left _ _)),(half_lt_self pp).trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
 refine ⟨A,O,K₀,d,kc,org,dis,(fun i=>⟨(ds i).1,(ds i).2.1⟩),?_,?_⟩
 · intro i s₀ y sy
   have nK:=avoid i s₀ (sy.trans (ds i).2.2.1) y
   have nA:=off i s₀ (sy.trans (ds i).2.2.2) y
   refine ⟨(fun h=>nK (Or.inl h)),?_⟩
   intro h
   rcases ann h with h'|⟨u,hu,eq⟩
   · exact nK (Or.inr h')
   · exact nA ⟨u,(show l<‖u.val‖ from hu).le,eq⟩
 · intro q qk qr windows good
   obtain ⟨e,W,f,K,_,qe,qw,wo,br,fc,ck,kl,fo,fp,pos,unit,sub,zero,total,excl,all⟩:=rooms q qk qr windows good
   refine ⟨e,W,f,K,qe,qw,wo,br,fc,ck,kl,fo,fp,pos,unit,sub,zero,total,excl,?_⟩
   intro p hp
   obtain ⟨i,ip,placed⟩:=all p hp
   refine ⟨i,⟨ip,placed⟩,?_⟩
   intro j other
   by_contra different
   exact (Set.disjoint_left.mp (dis different)) other.1 ip
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_physical_source_roster_places_the_entire_true_Stokes_test_support_at_arbitrarily_deep_real_material_points_of_every_label_and_owns_each_contributing_point_exactly_once_as_a_label
