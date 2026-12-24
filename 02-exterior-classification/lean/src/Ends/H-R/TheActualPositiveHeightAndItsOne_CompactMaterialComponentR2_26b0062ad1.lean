import C30RSeatEndsTheActualCompactMaterialLogarithmicCylinderStaysStrictlyChronologicallyOrderedForEveryRealHeightAndMeetsEvenTheClosureOfTheOriginalSectionAtMostOnce
import C30RSeatEndsDeepPhysicalReference
open Set Filter Function Metric Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- Positive height in a genuine compact log-normal cylinder.  Only the
EVENT is required to extend continuously to the rim; the real logarithm
of the two normal lengths generally goes to infinity at an ordinary
point of a mixed marked component.  This theorem never identifies the
zero-time corner with that nonzero old cut event. -/
theorem the_true_positive_recut_patches_and_their_individual_marked_one_sided_physical_limits_give_a_global_closed_spacetime_graph_on_the_same_compact_angular_body
    {C:Type*}[TopologicalSpace C][CompactSpace C]
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    (J:ℝ→ℝ→C→M)(old:C→M)(oldC:Continuous old)(d:ℝ)(dp:0<d)
    (order:∀r∈Ioo 0 d,∀a b:ℝ,a<b→∀y:C,Chronological H.g H.timeDirection (J r a y) (J r b y))
    (rooms:∀y:C,∃ε>0,∃V:Set C,IsOpen V ∧ y∈V ∧ ∃τ:ℝ×C→ℝ,
       ContinuousOn τ (Ioo 0 ε ×ˢ V) ∧ ContinuousOn (fun z:ℝ×C=>J z.1 (τ z) z.2) (Ioo 0 ε ×ˢ V) ∧
       (∀z∈Ioo 0 ε ×ˢ V,J z.1 (τ z) z.2∈(Subtype.val:H.outside→M) '' R.sectionSet) ∧
       Tendsto (fun z:ℝ×C=>J z.1 (τ z) z.2) (𝓝[Ioi (0:ℝ) ×ˢ univ] (0,y)) (𝓝 (old y))):
    ∃a>0,a≤d ∧ ∃(h:ℝ×C→ℝ)(g:ℝ×C→M),ContinuousOn h (Ioo 0 a ×ˢ univ) ∧
      ContinuousOn g (Ico 0 a ×ˢ univ) ∧ (∀y,g (0,y)=old y) ∧
      (∀z∈Ioo 0 a ×ˢ univ,g z=J z.1 (h z) z.2 ∧ g z∈(Subtype.val:H.outside→M) '' R.sectionSet) ∧
      ∀z∈Ioo 0 a ×ˢ univ,∀k,J z.1 k z.2∈closure ((Subtype.val:H.outside→M) '' R.sectionSet)↔k=h z:=by
  classical
  let A: Set M:=(Subtype.val:H.outside→M) '' R.sectionSet
  have free:=(H.the_ambient_closure_and_every_separated_closure_of_the_same_original_DOC_acausal_cut_have_no_chronologically_related_endpoints_in_either_direction_including_coincident_events R.sectionSet R.acausal).1
  have unique{r:ℝ}(rr:r∈Ioo 0 d)(y:C){k l:ℝ}(hk:J r k y∈closure A)(hl:J r l y∈closure A):k=l:=by
    rcases lt_trichotomy k l with s|s|s
    · exact False.elim (free _ hk _ hl (order r rr k l s y))
    · exact s
    · exact False.elim (free _ hl _ hk (order r rr l k s y))
  choose ε ep V op hit t ct cg valid limit using rooms
  let W:=fun m:C=>(Ioo (-(ε m)) (ε m)) ×ˢ V m
  let Ω:=⋃m:C,W m
  have wo(m:C):IsOpen (W m):=isOpen_Ioo.prod (op m)
  have oo:IsOpen Ω:=isOpen_iUnion wo
  have sub:({0}:Set ℝ)×ˢ (univ:Set C)⊆Ω:=by
    rintro ⟨r,y⟩ ⟨z,_⟩
    have e:r=0:=z;subst r
    exact mem_iUnion.mpr ⟨y,⟨neg_lt_zero.mpr (ep y),ep y⟩,hit y⟩
  obtain ⟨U,B,ou,_,u0,bs,cover⟩:=generalized_tube_lemma isCompact_singleton isCompact_univ oo sub
  obtain ⟨δ,δp,ball⟩:=Metric.mem_nhds_iff.mp (ou.mem_nhds (u0 (mem_singleton (0:ℝ))))
  let a:=min d δ
  have ap:0<a:=lt_min dp δp
  let D:Set (ℝ×C):=Ioo 0 a ×ˢ univ
  let Z:Set (ℝ×C):=Ico 0 a ×ˢ univ
  have zd:D⊆Z:=fun z hz=>⟨⟨hz.1.1.le,hz.1.2⟩,hz.2⟩
  have opened:IsOpen D:=isOpen_Ioo.prod isOpen_univ
  have member(z:ℝ×C)(hz:z∈Z):∃m:C,z∈W m:=by
    have r:z.1∈U:=ball (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hz.1.1];exact hz.1.2.trans_le (min_le_right d δ))
    exact mem_iUnion.mp (show z∈Ω from cover ⟨r,bs (mem_univ _)⟩)
  have genuine(z:ℝ×C)(hz:z∈D):∃k:ℝ,J z.1 k z.2∈A:=by
    obtain ⟨m,wm⟩:=member z (zd hz)
    exact ⟨t m z,valid m z ⟨⟨hz.1.1,wm.1.2⟩,wm.2⟩⟩
  let h:=fun z:ℝ×C=>if e:∃k:ℝ,J z.1 k z.2∈A then e.choose else 0
  have stays(z:ℝ×C)(hz:z∈D):J z.1 (h z) z.2∈A:=by
    have ex:=genuine z hz
    simp only [h,dif_pos ex]
    exact ex.choose_spec
  have fit(m:C)(z:ℝ×C)(hz:z∈D)(wm:z∈W m):h z=t m z:=by
    exact unique ⟨hz.1.1,hz.1.2.trans_le (min_le_left d δ)⟩ z.2 (subset_closure (stays z hz))
      (subset_closure (valid m z ⟨⟨hz.1.1,wm.1.2⟩,wm.2⟩))
  have hs:ContinuousOn h D:=by
    intro z hz
    obtain ⟨m,wm⟩:=member z (zd hz)
    have p:z∈Ioo 0 (ε m) ×ˢ V m:=⟨⟨hz.1.1,wm.1.2⟩,wm.2⟩
    have ct':ContinuousAt (t m) z:=(ct m z p).continuousAt ((isOpen_Ioo.prod (op m)).mem_nhds p)
    apply ContinuousAt.continuousWithinAt
    apply ct'.congr
    filter_upwards [opened.eventually_mem hz,(wo m).eventually_mem wm] with v vd vw
    exact (fit m v vd vw).symm
  let g:=fun z:ℝ×C=>if z.1=0 then old z.2 else J z.1 (h z) z.2
  let Plus:Set (ℝ×C):=Ioi (0:ℝ) ×ˢ univ
  let Zero:Set (ℝ×C):={z|z.1=0}
  have posmatch(m:C)(z:ℝ×C)(hz:z∈D)(wm:z∈W m):g z=J z.1 (t m z) z.2:=by
    simp only [g,if_neg hz.1.1.ne',fit m z hz wm]
  have gs:ContinuousOn g Z:=by
    intro z hz
    by_cases z0:z.1=0
    · rcases z with ⟨r,y⟩
      change r=0 at z0;subst r
      have wy:((0:ℝ),y)∈W y:=⟨⟨neg_lt_zero.mpr (ep y),ep y⟩,hit y⟩
      have split:Z=(Z∩Zero)∪(Z∩Plus):=by
        ext x
        constructor
        · intro xz
          rcases eq_or_lt_of_le xz.1.1 with eq|lt
          · exact Or.inl ⟨xz,eq.symm⟩
          · exact Or.inr ⟨xz,lt,mem_univ _⟩
        · exact fun h=>h.elim And.left And.left
      have at0:g (0,y)=old y:=by simp only [g,if_true]
      change Tendsto g (𝓝[Z] (0,y)) (𝓝 (g (0,y)))
      rw [at0,split,nhdsWithin_union,tendsto_sup]
      constructor
      · have mark:Tendsto (old∘Prod.snd) (𝓝[Z∩Zero] ((0:ℝ),y)) (𝓝 (old y)):=(oldC.comp continuous_snd).continuousAt.continuousWithinAt
        apply mark.congr'
        filter_upwards [self_mem_nhdsWithin] with x hx
        simp only [g,if_pos (show x.1=0 from hx.2),Function.comp_apply]
      · have lim:Tendsto (fun v:ℝ×C=>J v.1 (t y v) v.2) (𝓝[Z∩Plus] ((0:ℝ),y)) (𝓝 (old y)):=
          (limit y).mono_left (nhdsWithin_mono _ inter_subset_right)
        apply lim.congr'
        filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds ((wo y).mem_nhds wy)] with v vz rv
        exact (posmatch y v ⟨⟨vz.2.1,vz.1.1.2⟩,mem_univ _⟩ rv).symm
    · have pp:0<z.1:=lt_of_le_of_ne hz.1.1 (Ne.symm z0)
      have dz:z∈D:=⟨⟨pp,hz.1.2⟩,hz.2⟩
      obtain ⟨m,wm⟩:=member z hz
      have md:z∈Ioo 0 (ε m) ×ˢ V m:=⟨⟨pp,wm.1.2⟩,wm.2⟩
      have cc:ContinuousAt (fun v:ℝ×C=>J v.1 (t m v) v.2) z:=(cg m z md).continuousAt ((isOpen_Ioo.prod (op m)).mem_nhds md)
      apply ContinuousAt.continuousWithinAt
      apply cc.congr_of_eventuallyEq
      filter_upwards [opened.mem_nhds dz,(wo m).mem_nhds wm] with u ud uw
      exact posmatch m u ud uw
  refine ⟨a,ap,min_le_left d δ,h,g,hs,gs,fun y=>by simp only [g,if_true],?_,?_⟩
  · intro z hz
    have same:g z=J z.1 (h z) z.2:=if_neg hz.1.1.ne'
    exact ⟨same,same.symm ▸ stays z hz⟩
  · intro z hz k
    constructor
    · exact fun q=>unique ⟨hz.1.1,hz.1.2.trans_le (min_le_left d δ)⟩ z.2 q (subset_closure (stays z hz))
    · rintro rfl;exact subset_closure (stays z hz)

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_positive_recut_patches_and_their_individual_marked_one_sided_physical_limits_give_a_global_closed_spacetime_graph_on_the_same_compact_angular_body
