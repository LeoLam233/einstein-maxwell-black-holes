import C30RSeatEndsTheActualLocallyEmbeddedSelectedCofinalHalfRoomsHaveOneInjectivePositiveSourceThroughoutAUniformShelfEvenWhenThePhysicalRimRepeatsAnEventR4
import C30RSeatEndsWholeSeparatedSourceCollar
import C30RSeatEndsTheSamePhysicalSectionHasDisjointOriginalLabelledCountingRoomsOutsideOneHonestCompactQuotientRemainderBeforeCountingAnyReferenceFibreR2
import TOD6_HORIZON_ACTUAL_SEPARATED_LOCAL_PROJECTION_JOINT_LIFT_R3
import C30RSeatEndsTheConnectedPhysicalSideOfAnActualSeparatedLabelCannotCrossTheTwoRealNullAxesAndEveryNearbyInteriorLabelReadsTheSamePositiveQuadrantR2

open Set Filter Function Topology Metric
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section

/-- In a single source half-room it suffices to approach one chosen
physical side along some points. The actual two disjoint exterior sides
then force the entire smaller half-room into that side. -/
private theorem one_source_contact_selects_the_whole_connected_open_half_room
    {M C:Type*}[TopologicalSpace M][TopologicalSpace C][LocallyConnectedSpace C]
    (E:Set M)(a:ℝ)(ap:0<a)(G:ℝ×C→M)(y:C)
    (p:M)(atPoint:G (0,y)=p)(B:OriginalLocalExteriorBranchPair E p)
    (gc:ContinuousOn G (Ico 0 a ×ˢ (univ:Set C)))
    (entered:∀z∈Ioo 0 a ×ˢ (univ:Set C),G z∈E)
    (touch:∃ᶠ z in 𝓝[Ioi (0:ℝ) ×ˢ (univ:Set C)] ((0:ℝ),y),G z∈B.pos):
    ∀ᶠ z in 𝓝[Ioi (0:ℝ) ×ˢ (univ:Set C)] ((0:ℝ),y),G z∈B.pos:=by
  let D:=Ico (0:ℝ) a ×ˢ (univ:Set C)
  let plus:=Ioi (0:ℝ) ×ˢ (univ:Set C)
  have valid:((0:ℝ),y)∈D:=⟨⟨le_rfl,ap⟩,trivial⟩
  have bw:B.window∈𝓝 (G (0,y)):=atPoint.symm ▸ B.window_nhds
  have window:G ⁻¹' B.window∈𝓝[D] ((0:ℝ),y):=(gc _ valid).tendsto bw
  obtain ⟨U,Un,good⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.mp window
  obtain ⟨T,Tn,V,Vn,uv⟩:=mem_nhds_prod_iff.mp Un
  obtain ⟨b,bp,rad⟩:=Metric.mem_nhds_iff.mp Tn
  obtain ⟨A,⟨ao,ay,ac⟩,av⟩:=(LocallyConnectedSpace.open_connected_basis y).mem_iff.mp Vn
  let s:=min a b
  have sp:0<s:=lt_min ap bp
  let D':=Ioo (0:ℝ) s ×ˢ A
  have in_open:D'⊆Ioo (0:ℝ) a ×ˢ (univ:Set C):=fun z hz=>
    ⟨⟨hz.1.1,hz.1.2.trans_le (min_le_left _ _)⟩,trivial⟩
  have in_closed:D'⊆D:=fun z hz=>⟨⟨hz.1.1.le,(in_open hz).1.2⟩,trivial⟩
  have win(z:ℝ×C)(inD:z∈D'):G z∈B.window:=by
    have rt:z.1∈T:=by
      apply rad
      change dist z.1 (0:ℝ)<b
      rw [Real.dist_eq,sub_zero,abs_of_pos inD.1.1]
      exact inD.1.2.trans_le (min_le_right _ _)
    exact good ⟨uv ⟨rt,av inD.2⟩,in_closed inD⟩
  have freqBox:D'∈𝓝[plus] ((0:ℝ),y):=by
    have rlt:∀ᶠ z:ℝ×C in 𝓝 ((0:ℝ),y),z.1<s:=
      (continuous_fst.tendsto ((0:ℝ),y)).eventually (Iio_mem_nhds sp)
    have ang:∀ᶠ z:ℝ×C in 𝓝 ((0:ℝ),y),z.2∈A:=
      (continuous_snd.tendsto ((0:ℝ),y)).eventually (ao.mem_nhds ay)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds rlt,
        mem_nhdsWithin_of_mem_nhds ang] with z hp hr ha
    exact ⟨⟨hp.1,hr⟩,ha⟩
  have cc:IsPreconnected (G '' D'):=
    (isPreconnected_Ioo.prod ac.isPreconnected).image G (gc.mono in_closed)
  have covered:G '' D' ⊆ B.pos∪B.neg:=by
    rintro _ ⟨z,hz,rfl⟩
    exact B.cover ⟨entered z (in_open hz),win z hz⟩
  rcases cc.subset_or_subset B.pos_open B.neg_open B.disjoint_sides covered with yes|no
  · exact mem_of_superset freqBox (fun z hz=>yes ⟨z,hz,rfl⟩)
  · obtain ⟨z,hpos,hin⟩:=(touch.and_eventually freqBox).exists
    exact False.elim (Set.disjoint_left.mp B.disjoint_sides hpos (no ⟨z,hin,rfl⟩))

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- Angularly local exhaustion takes the original labels as inputs.  On the
connected positive half-neighbourhood it also selects the entire true
side, uniformly over this same compact material component.  The finite
edge map is allowed to repeat a spacetime event. -/
theorem angularly_local_material_exhaustion_of_a_true_component_also_places_its_whole_positive_recut_in_any_original_open_window_of_its_separated_labels
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 (c:edgeComponents R.sectionSet)[LocallyConnectedSpace ↥c.val](a:ℝ)(ap:0<a)(G:ℝ×↥c.val→M)
 (gc:ContinuousOn G (Ico 0 a×ˢuniv))(edge:∀y:↥c.val,G (0,y)=y.val.val.point)
 (doc:∀z∈Ioo (0:ℝ) a×ˢ(univ:Set ↥c.val),G z∈H.outside)
 (reader:∀y:↥c.val,∀N∈𝓝 y,∀b>0,∀ᶠ l:ActualS1OriginalLabel H in 𝓝 y.val.val,
    ∀p:H.outside,l.point=p.val→p∈R.sectionSet→∃r∈Ioo 0 a,r<b ∧ ∃z∈N,G (r,z)=p.val)
 (B:∀x∈H.outside,OriginalLocalExteriorBranchPair H.outside x)
 (W:Set (ActualS1OriginalLabel H))(wo:IsOpen W)(inW:∀y:↥c.val,y.val.val∈W):
 ∃s∈Ioo (0:ℝ) a,∀r∈Ioo (0:ℝ) s,∀y:↥c.val,∀p:H.outside,p.val=G (r,y)→ originalActualExteriorCanonicalInterior H.outside B p∈W:=by
 classical
 let C:=↥c.val
 let Z:=ActualS1OriginalLabel H
 let ι:=originalActualExteriorCanonicalInterior H.outside B
 let old:C→Z:=fun y=>y.val.val
 let Plus:=Ioi (0:ℝ)×ˢ(univ:Set C)
 let K:Set (ℝ×C):={z|0<z.1→∀p:H.outside,p.val=G z→ι p∈W}
 have touch:=angularly_local_exhaustion_of_the_original_marked_section_gives_the_true_positive_source_contact_at_every_finite_label R (fun y:↥c.val=>y.val) a G reader
 have inc:({0}:Set ℝ)×ˢ(univ:Set C) ⊆ interior K:=by
   rintro ⟨r,y⟩ ⟨yr,_⟩
   have rz:r=0:=yr
   subst r
   obtain ⟨U,V,E,uo,vo,_,_,pers,atOrigin,into⟩:=
     H.actualS1_any_true_open_label_window_contains_a_persistent_original_physical_branch (old y) W univ wo (inW y) isOpen_univ (mem_univ _)
   obtain ⟨pair,eq,_⟩:=pers (old y).point atOrigin.1
   have land:∀ᶠ z in 𝓝[Plus] ((0:ℝ),y),G z∈V:=by
     have te:=touch y V atOrigin.2
     rw [←eq] at te ⊢
     exact one_source_contact_selects_the_whole_connected_open_half_room H.outside a ap G y (old y).point (edge y) pair gc doc te
   have nu:U∈𝓝 (G (0,y)):=(edge y).symm ▸ uo.mem_nhds atOrigin.1
   have inU:G ⁻¹' U∈𝓝[Ico (0:ℝ) a×ˢ(univ:Set C)] ((0:ℝ),y):=(gc _ ⟨⟨le_rfl,ap⟩,mem_univ _⟩).tendsto nu
   obtain ⟨Z₀,Zn,Zh⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.mp inU
   have cap:∀ᶠ z:ℝ×C in 𝓝 ((0:ℝ),y),z.1<a:=(continuous_fst.tendsto ((0:ℝ),y)).eventually (Iio_mem_nhds ap)
   have good:∀ᶠ z in 𝓝[Plus] ((0:ℝ),y),∀p:H.outside,p.val=G z→ι p∈W:=by
     filter_upwards [land,mem_nhdsWithin_of_mem_nhds Zn,mem_nhdsWithin_of_mem_nhds cap,self_mem_nhdsWithin] with z v nz za po
     intro p gp
     have aU:G z∈U:=Zh ⟨nz,⟨⟨po.1.le,za⟩,po.2⟩⟩
     apply into
     have pU:p.val∈U:=gp.symm ▸ aU
     have pV:p.val∈V:=gp.symm ▸ v
     exact ⟨pU,vo.mem_nhds pV⟩
   obtain ⟨N,Nn,Nv⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.mp good
   apply mem_interior_iff_mem_nhds.mpr
   exact mem_of_superset Nn (fun {z} zn pos=>Nv ⟨zn,⟨pos,mem_univ _⟩⟩)
 letI :T2Space Z:=H.original_exterior_actual_separated_completion_is_Hausdorff
 obtain ⟨l,lc⟩:=c.property
 have ck:IsCompact c.val:=lc ▸ ((H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 l).2.1
 letI :CompactSpace C:=isCompact_iff_compactSpace.mp ck
 obtain ⟨N,A,no,_,zero,whole,rect⟩:=generalized_tube_lemma (isCompact_singleton (x:=(0:ℝ))) (isCompact_univ (X:=C)) isOpen_interior inc
 obtain ⟨δ,dp,band⟩:=Metric.mem_nhds_iff.mp (no.mem_nhds (zero (mem_singleton _)))
 let s:ℝ:=(min a δ)/2
 have sp:0<s:=half_pos (lt_min ap dp)
 have lt₀:s<a ∧ s<δ:=⟨(half_lt_self (lt_min ap dp)).trans_le (min_le_left _ _),(half_lt_self (lt_min ap dp)).trans_le (min_le_right _ _)⟩
 refine ⟨s,⟨sp,lt₀.1⟩,?_⟩
 intro r hr y p eq
 have rN:r∈N:=band (by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hr.1] using hr.2.trans lt₀.2)
 exact (interior_subset (rect (show (r,y)∈N×ˢA from ⟨rN,whole (mem_univ _)⟩))) hr.1 p eq
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.angularly_local_material_exhaustion_of_a_true_component_also_places_its_whole_positive_recut_in_any_original_open_window_of_its_separated_labels
