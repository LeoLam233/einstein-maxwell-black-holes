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

/-- The same actual recut can be used as a single integration source on
a whole deep shelf. At zero, the true boundary map is into SEPARATED
labels; at positive radii the map is into the old S₁ itself. Distinct
rim labels can have exactly the same spacetime event. The inputs are
only the local written half-room, its native local inverse, and some
positive points approaching the specified *physical* side at each
mark. No injectivity in the stationary quotient is used. -/
theorem the_true_selected_half_rooms_of_the_actual_section_give_one_uniform_globally_injective_deep_source_even_when_different_finite_labels_have_the_same_spacetime_point
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    (c:edgeComponents R.sectionSet)[LocallyConnectedSpace ↥c.val]
    (a:ℝ)(ap:0<a)(G:ℝ×↥c.val→M)
    (gc:ContinuousOn G (Ico 0 a ×ˢ (univ:Set ↥c.val)))
    (edge:∀y:↥c.val,G (0,y)=y.val.val.point)
    (sectionRead:∀z∈Ioo 0 a ×ˢ (univ:Set ↥c.val),∃p:R.sectionSet,G z=p.val.val)
    (native:∀y:↥c.val,∃O∈𝓝 ((0:ℝ),y),(O ∩ (Ioo 0 a ×ˢ (univ:Set ↥c.val))).InjOn G)
    (sideContact:∀(y:↥c.val)(V:Set M),V∈y.val.val.germ→
      ∃ᶠ z in 𝓝[Ioi (0:ℝ) ×ˢ (univ:Set ↥c.val)] ((0:ℝ),y),G z∈V):
    ∃δ∈Ioo (0:ℝ) a,(Ioo (0:ℝ) δ ×ˢ (univ:Set ↥c.val)).InjOn G:=by
  classical
  let C:=↥c.val
  let Z:=ActualS1OriginalLabel H
  letI :T2Space Z:=H.original_exterior_actual_separated_completion_is_Hausdorff
  obtain ⟨l,lc⟩:=c.property
  have compact:IsCompact c.val:=by
    rw [←lc]
    exact ((H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 l).2.1
  letI :CompactSpace C:=isCompact_iff_compactSpace.mp compact
  let A:=↥(Icc (0:ℝ) (a/2))
  let o:A:=⟨0,le_rfl,(half_pos ap).le⟩
  let old:C→Z:=fun y=>y.val.val
  have oldC:Continuous old:=continuous_subtype_val.comp continuous_subtype_val
  let inc:A×C→ℝ×C:=fun z=>(z.1.val,z.2)
  let G₀:=G∘inc
  have incC:Continuous inc:=(continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have incD:∀z:A×C,inc z∈Ico (0:ℝ) a ×ˢ (univ:Set C):=fun z=>
    ⟨⟨z.1.property.1,z.1.property.2.trans_lt (half_lt_self ap)⟩,trivial⟩
  have gcont:Continuous G₀:=continuous_iff_continuousAt.mpr (fun z=>
    (gc _ (incD z)).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨incC.continuousAt.tendsto,Eventually.of_forall incD⟩))
  have enters:∀z∈Ioo (0:ℝ) a ×ˢ (univ:Set C),G z∈H.outside:=by
    intro z inside;obtain ⟨p,e⟩:=sectionRead z inside
    exact e.symm ▸ p.val.property
  let pair:=fun (p:M)(hp:p∈H.outside)=>Classical.choice (H.original_exterior_actual_local_branch_pair_at_all_closure (subset_closure hp))
  let ι:=originalActualExteriorCanonicalInterior H.outside pair
  have doc(z:A×C)(pos:0<z.1.val):G₀ z∈H.outside:=enters _ ⟨⟨pos,(incD z).1.2⟩,trivial⟩
  let K:A×C→Z:=fun z=>if h:0<z.1.val then ι ⟨G₀ z,doc z h⟩ else old z.2
  have zero(y:C):K (o,y)=old y:=by simp [K,o]
  have unwrap(z:A×C):(K z).point=G₀ z:=by
    by_cases h:0<z.1.val
    · simp only [K,dif_pos h];rfl
    · have eq:z.1.val=0:=le_antisymm (le_of_not_gt h) z.1.property.1
      simp only [K,dif_neg h]
      change (old z.2).point=G (z.1.val,z.2)
      rw [eq];exact (edge _).symm
  have kj:Injective (fun y:C=>K (o,y)):=by
    intro y v h
    exact Subtype.ext (Subtype.ext ((zero y).symm.trans (h.trans (zero v))))
  have kcont(y:C):ContinuousAt K (o,y):=by
    obtain ⟨U,V,W,uo,vo,_,_,pers,mark,_⟩:=
      H.actualS1_any_true_open_label_window_contains_a_persistent_original_physical_branch
        (old y) univ univ isOpen_univ (mem_univ _) isOpen_univ (mem_univ _)
    let win:=OriginalExteriorSideGerm.sideWindow (sheets:=originalExteriorSideLabels H.outside) U V
    have wo:IsOpen win:=OriginalExteriorSideGerm.isOpen_side_window U V uo vo
    obtain ⟨B,bv,_⟩:=pers (old y).point mark.1
    have gl:∀ᶠ z in 𝓝[Ioi (0:ℝ) ×ˢ (univ:Set C)] ((0:ℝ),y),G z∈V:=by
      have touch:=sideContact y V mark.2
      rw [←bv] at touch ⊢
      exact one_source_contact_selects_the_whole_connected_open_half_room H.outside a ap G y (old y).point (edge y) B gc enters touch
    obtain ⟨N,Nn,nv⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.mp gl
    have nearN:∀ᶠ z in 𝓝 (o,y),inc z∈N:=(incC.tendsto (o,y)).eventually Nn
    have inzero:∀ᶠ z:A×C in 𝓝 (o,y),old z.2∈win:=
      ((oldC.comp continuous_snd).tendsto (o,y)).eventually (wo.mem_nhds mark)
    have within:G₀ (o,y)∈U:=Eq.mpr (congrArg (fun p:M=>p∈U) (edge y)) mark.1
    have inside:∀ᶠ z in 𝓝 (o,y),G₀ z∈U:=(gcont.tendsto (o,y)).eventually (uo.mem_nhds within)
    have belongs:∀ᶠ z in 𝓝 (o,y),K z∈win:=by
      filter_upwards [nearN,inzero,inside] with z zn zo zu
      by_cases h:0<z.1.val
      · simp only [K,dif_pos h]
        exact ⟨zu,vo.mem_nhds (nv ⟨zn,⟨h,trivial⟩⟩)⟩
      · simpa only [K,dif_neg h] using zo
    have proj:Tendsto (OriginalExteriorSideGerm.point ∘ K) (𝓝 (o,y)) (𝓝 (old y).point):=by
      have same:OriginalExteriorSideGerm.point ∘ K=G₀:=funext unwrap
      rw [same,←edge y]
      exact gcont.tendsto (o,y)
    change Tendsto K (𝓝 (o,y)) (𝓝 (K (o,y)))
    rw [zero]
    exact original_actual_tendsto_from_local_projection_on_one_fixed_label _ win
      (original_actual_persistent_label_projection_is_embedding H.outside U V W pers) K _ (old y) mark belongs proj
  have nearInj(y:C):∃U:Set (A×C),U∈𝓝 (o,y) ∧ U.InjOn K:=by
    obtain ⟨O,On,oi⟩:=native y
    refine ⟨inc ⁻¹' O,(incC.tendsto (o,y)).eventually On,?_⟩
    intro p hp q hq eq
    have same:G₀ p=G₀ q:=(unwrap p).symm.trans ((congrArg OriginalExteriorSideGerm.point eq).trans (unwrap q))
    by_cases pp:0<p.1.val
    · by_cases qp:0<q.1.val
      · have x:=oi ⟨hp,⟨⟨pp,(incD p).1.2⟩,trivial⟩⟩ ⟨hq,⟨⟨qp,(incD q).1.2⟩,trivial⟩⟩ same
        exact Prod.ext (Subtype.ext (congrArg (Prod.fst:ℝ×C→ℝ) x)) (congrArg (Prod.snd:ℝ×C→C) x)
      · have zq:q.1.val=0:=le_antisymm (le_of_not_gt qp) q.1.property.1
        have qo:q=(o,q.2):=Prod.ext (Subtype.ext zq) rfl
        have inside:G₀ q∈H.outside:=same ▸ doc p pp
        have zeroG:G₀ q=(old q.2).point:=(congrArg G₀ qo).trans (edge q.2)
        exact False.elim (q.2.val.property.2 (zeroG ▸ inside))
    · have zp:p.1.val=0:=le_antisymm (le_of_not_gt pp) p.1.property.1
      have po:p=(o,p.2):=Prod.ext (Subtype.ext zp) rfl
      by_cases qp:0<q.1.val
      · have inside:G₀ p∈H.outside:=same.symm ▸ doc q qp
        have zeroG:G₀ p=(old p.2).point:=(congrArg G₀ po).trans (edge p.2)
        exact False.elim (p.2.val.property.2 (zeroG ▸ inside))
      · have zq:q.1.val=0:=le_antisymm (le_of_not_gt qp) q.1.property.1
        have qo:q=(o,q.2):=Prod.ext (Subtype.ext zq) rfl
        have lm:K (o,p.2)=K (o,q.2):=(congrArg K po).symm.trans (eq.trans (congrArg K qo))
        exact Prod.ext (Subtype.ext (zp.trans zq.symm)) (kj lm)
  obtain ⟨O,Oo,oh,one⟩:=compact_injectively_marked_separated_source_and_the_true_locally_embedded_original_rooms_make_the_entire_positive_time_graph_one_jointly_injective_source_collar o K kj kcont nearInj
  obtain ⟨v,vp,ball⟩:=Metric.mem_nhds_iff.mp (Oo.mem_nhds oh)
  let δ:=min (a/2) v
  have dp:0<δ:=lt_min (half_pos ap) vp
  have fit(z:ℝ×C)(hz:z∈Ioo 0 δ×ˢ (univ:Set C)):
      ∃z':A×C,z'.1∈O ∧ 0<z'.1.val ∧ inc z'=z:=by
    let r:A:=⟨z.1,hz.1.1.le,(hz.1.2.trans_le (min_le_left _ _)).le⟩
    refine ⟨(r,z.2),?_,hz.1.1,rfl⟩
    apply ball
    change dist z.1 (0:ℝ)<v
    rw [Real.dist_eq,sub_zero,abs_of_pos hz.1.1]
    exact hz.1.2.trans_le (min_le_right _ _)
  refine ⟨δ,⟨dp,(min_le_left _ _).trans_lt (half_lt_self ap)⟩,?_⟩
  intro p hp q hq eq
  obtain ⟨p',po,pp,pe⟩:=fit p hp
  obtain ⟨q',qo,qp,qe⟩:=fit q hq
  have amb:G₀ p'=G₀ q':=by simpa only [G₀,Function.comp_apply,pe,qe] using eq
  have lab:K p'=K q':=by
    simp only [K,dif_pos pp,dif_pos qp]
    exact congrArg ι (Subtype.ext amb)
  have sub:p'=q':=one ⟨po,trivial⟩ ⟨qo,trivial⟩ lab
  exact pe.symm.trans ((congrArg inc sub).trans qe)

/-- The full marked source-room statement that the original positive
recut already pays, when keeping the actual angular coordinate of its
physical local inverse, supplies the required contact. It is enough that
this old finite label is in the closure of the SAME old section: no
separate convergent sequence or boundary injectivity hypothesis. -/
theorem angularly_local_exhaustion_of_the_original_marked_section_gives_the_true_positive_source_contact_at_every_finite_label
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    {C:Type*}[TopologicalSpace C](old:C→edgeOf R.sectionSet)(a:ℝ)(G:ℝ×C→M)
    (reader:∀(y:C)(W:Set C),W∈𝓝 y→∀b>0,∀ᶠ k:ActualS1OriginalLabel H in 𝓝 (old y).val,
      ∀p:H.outside,k.point=p.val→p∈R.sectionSet→∃r∈Ioo 0 a,r<b ∧ ∃m∈W,G (r,m)=p.val):
    ∀(y:C)(V:Set M),V∈(old y).val.germ→
      ∃ᶠ z in 𝓝[Ioi (0:ℝ) ×ˢ (univ:Set C)] ((0:ℝ),y),G z∈V:=by
  intro y V v absent
  let P:=Ioi (0:ℝ)×ˢ(univ:Set C)
  obtain ⟨N,Nn,none⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (show {z:ℝ×C|G z∉V}∈𝓝[P] ((0:ℝ),y) from absent)
  obtain ⟨T,Tn,W,Wn,win⟩:=mem_nhds_prod_iff.mp Nn
  obtain ⟨b,bp,ball⟩:=Metric.mem_nhds_iff.mp Tn
  have read:=reader y W Wn b bp
  have matched:=all_nearby_original_interior_labels_observe_any_prescribed_relative_neighborhood_of_the_given_true_side
    (H:=H) (old y).val V v
  have boundary:(old y).val∈closure (actualS1OriginalInteriorLabels H R.sectionSet):=(old y).property.1
  obtain ⟨k,⟨sk,chosen⟩,hasPoint⟩:=mem_closure_iff_nhds.mp boundary _ (read.and matched)
  obtain ⟨p,hp,e⟩:=hasPoint
  have interior:k.point∈H.outside:=e ▸ p.property
  have pv:p.val∈V:=e.symm ▸ chosen interior
  obtain ⟨r,rr,rb,m,mW,eq⟩:=sk p e.symm hp
  have rT:r∈T:=by
    apply ball
    change dist r (0:ℝ)<b
    rw [Real.dist_eq,sub_zero,abs_of_pos rr.1]
    exact rb
  exact (none (show (r,m)∈N∩P from ⟨win ⟨rT,mW⟩,⟨rr.1,trivial⟩⟩)) (eq.symm ▸ pv)

/-- The required injectivity at a boundary mark is paid by the TWO
actual material normal coordinates, not by the moving angular map on
the recut. They need only approach their actual finite axial values,
which may be unequal and one of which may be nonzero. -/
theorem the_positive_raw_normal_pair_with_continuous_finite_axial_limit_and_product_radius_identifies_the_actual_half_room_source_without_a_smooth_log_at_the_edge
    {C X:Type*}[TopologicalSpace C][TopologicalSpace X](y:C)
    (a:ℝ)(G:ℝ×C→X)(F:ℝ×ℝ×C→X)(u v:ℝ)(α β:ℝ×C→ℝ)
    (room:∃E:OpenPartialHomeomorph (ℝ×ℝ×C) X,(u,v,y)∈E.source ∧
      F=ᶠ[𝓝 (u,v,y)] E)
    (pair:Tendsto (fun z:ℝ×C=>(α z,β z,z.2))
      (𝓝[Ioi (0:ℝ)×ˢ(univ:Set C)] ((0:ℝ),y)) (𝓝 (u,v,y)))
    (written:∀ᶠ z in 𝓝[Ioi (0:ℝ)×ˢ(univ:Set C)] ((0:ℝ),y),
      α z*β z=z.1^2 ∧ G z=F (α z,β z,z.2)):
    ∃O∈𝓝 ((0:ℝ),y),(O∩(Ioo 0 a×ˢ(univ:Set C))).InjOn G:=by
  obtain ⟨E,inE,reflect⟩:=room
  let plus:=Ioi (0:ℝ)×ˢ(univ:Set C)
  let lift:=fun z:ℝ×C=>(α z,β z,z.2)
  let valid:Set (ℝ×C):={z|lift z∈E.source ∧ α z*β z=z.1^2 ∧ G z=E (lift z)}
  have ne:valid∈𝓝[plus] ((0:ℝ),y):=by
    filter_upwards [pair.eventually (E.open_source.mem_nhds inE),written,
        pair.eventually reflect] with z source row rE
    exact ⟨source,row.1,row.2.trans rE⟩
  obtain ⟨O,On,ins⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.mp ne
  refine ⟨O,On,?_⟩
  intro p hp q hq eq
  have hp':p∈valid:=ins ⟨hp.1,⟨hp.2.1.1,trivial⟩⟩
  have hq':q∈valid:=ins ⟨hq.1,⟨hq.2.1.1,trivial⟩⟩
  have same:lift p=lift q:=E.injOn hp'.1 hq'.1 (hp'.2.2.symm.trans (eq.trans hq'.2.2))
  have mul:α p*β p=α q*β q:=congrArg (fun w:ℝ×ℝ×C=>w.1*w.2.1) same
  have sq:p.1^2=q.1^2:=hp'.2.1.symm.trans (mul.trans hq'.2.1)
  have ppos:=hp.2.1.1; have qpos:=hq.2.1.1
  have rr:p.1=q.1:=by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with h|h
    · exact h
    · linarith only [h,ppos,qpos]
  exact Prod.ext rr (congrArg (fun w:ℝ×ℝ×C=>w.2.2) same)

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_selected_half_rooms_of_the_actual_section_give_one_uniform_globally_injective_deep_source_even_when_different_finite_labels_have_the_same_spacetime_point

#print axioms EMClassification.C30RSeatEnds.angularly_local_exhaustion_of_the_original_marked_section_gives_the_true_positive_source_contact_at_every_finite_label

#print axioms EMClassification.C30RSeatEnds.the_positive_raw_normal_pair_with_continuous_finite_axial_limit_and_product_radius_identifies_the_actual_half_room_source_without_a_smooth_log_at_the_edge
