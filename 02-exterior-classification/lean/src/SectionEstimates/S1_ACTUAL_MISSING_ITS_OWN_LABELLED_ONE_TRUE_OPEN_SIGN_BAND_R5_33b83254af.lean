import TOD4_TOD5_S1_ACTUAL_FREQUENT_SAME_GERM_CONTACT_LIFTS_INTO_THE_TRUE_LABELLED_CLOSURE_R4
import TOD4_TOD5_S1_ACTUAL_CANONICAL_WEAK_SUPPORT_OLD_SIDE_BANDS_KEEP_ONLY_THE_CORRECT_ORIGINAL_HORIZON

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

/-- Missing the old cut in the same labelled closure already
provides a connected cut-free ambient patch in its own within
germ. The old cut may still accumulate at the very same
ambient event through the other original label. -/
theorem ClassificationInput.actualS1_missing_its_own_old_cut_closure_pays_a_true_connected_cut_free_germ
    (H : ClassificationInput (M:=M) (S:=S)) (a : H.outside) (l : ActualS1OriginalLabel H)
    (Z : l∉closure (actualS1OriginalInteriorLabels H (H.cutComponent a))) :
    ∃ V : Set H.outside,IsPreconnected V ∧ Disjoint V (H.cutComponent a) ∧
      (Subtype.val : H.outside→M) '' V ∈ l.germ := by
  have no : ∀ᶠ q in l.germ,q∉(Subtype.val : H.outside→M) '' H.cutComponent a := by
    by_contra n
    exact Z ((H.actualS1_same_frequent_germ_contact_iff_true_labelled_closure (H.cutComponent a) l).mpr n)
  obtain ⟨D,⟨B,R⟩,_,g⟩ := l.actual
  have patch (D : Set M) (DD : D⊆H.outside)
      (C : ∀ U∈𝓝 l.point,∃ V∈𝓝 l.point,V⊆U∧IsPreconnected (D∩V))
      (F : l.germ=𝓝[D] l.point) :
      ∃ V : Set H.outside,IsPreconnected V ∧ Disjoint V (H.cutComponent a) ∧
        (Subtype.val : H.outside→M) '' V ∈ l.germ := by
    rw [F] at no
    obtain ⟨U,UN,UR⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp no
    obtain ⟨W,WN,WU,WC⟩ := C U UN
    let A := D∩W
    let V := (Subtype.val : H.outside→M) ⁻¹' A
    let i : A→H.outside := fun x=>⟨x.val,DD x.property.1⟩
    let _ : PreconnectedSpace A := isPreconnected_iff_preconnectedSpace.mp WC
    have ic : Continuous i := continuous_subtype_val.subtype_mk _
    have ie : range i=V := by
      ext x
      constructor
      · rintro ⟨q,rfl⟩
        exact q.property
      · intro X
        exact ⟨⟨x.val,X⟩,Subtype.ext rfl⟩
    have VI : (Subtype.val : H.outside→M) '' V=A := by
      ext x
      constructor
      · rintro ⟨z,Z,rfl⟩
        exact Z
      · intro X
        exact ⟨⟨x,DD X.1⟩,X,rfl⟩
    refine ⟨V,ie ▸ isPreconnected_range ic,?_,?_⟩
    · apply Set.disjoint_left.mpr
      intro x X Y
      exact UR ⟨WU X.2,X.1⟩ ⟨x,Y,rfl⟩
    · rw [VI,F]
      exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds WN)
  rcases R with r|r
  · rw [r] at g
    exact patch B.pos B.pos_in B.pos_cofinal g
  · rw [r] at g
    exact patch B.neg B.neg_in B.neg_cofinal g

/-- The old side bands form exactly the complement to the
old cut's separated closure. This is the artificial-rim
label split used before deforming the weak graph. -/
theorem ClassificationInput.actualS1_true_old_sign_bands_partition_the_complement_of_the_same_labelled_old_cut
    (H : ClassificationInput (M:=M) (S:=S)) (a : H.outside) (S0 : ActualS1RetainedOriginalSides H a) :
    let P := actualS1OriginalLabelledOldSideBand H a S0.past
    let F := actualS1OriginalLabelledOldSideBand H a S0.future
    Disjoint P F ∧ P∪F=(closure (actualS1OriginalInteriorLabels H (H.cutComponent a)))ᶜ := by
  intro P F
  have D : Disjoint ((Subtype.val : H.outside→M) '' S0.past)
      ((Subtype.val : H.outside→M) '' S0.future) := by
    apply Set.disjoint_left.mpr
    rintro q ⟨x,X,rfl⟩ ⟨y,Y,E⟩
    exact Set.disjoint_left.mp S0.disjoint X (Subtype.ext E ▸ Y)
  constructor
  · apply Set.disjoint_left.mpr
    intro l L R
    let _ : NeBot l.germ := l.germ_neBot
    have A : ∀ᶠ q in l.germ,q∈(Subtype.val : H.outside→M) '' S0.past := L.1
    have B : ∀ᶠ q in l.germ,q∈(Subtype.val : H.outside→M) '' S0.future := R.1
    obtain ⟨q,Q,W⟩ := (A.and B).exists
    exact Set.disjoint_left.mp D Q W
  · ext l
    constructor
    · rintro (L|R)
      · exact L.2
      · exact R.2
    · intro Z
      obtain ⟨V,C,R,VG⟩ :=
        H.actualS1_missing_its_own_old_cut_closure_pays_a_true_connected_cut_free_germ a l Z
      have cov : V⊆S0.past∪S0.future := by
        intro x X
        have A : x∈S0.past∪S0.future∪H.cutComponent a := by rw [S0.cover]; exact mem_univ _
        exact A.elim id (fun B=>(Set.disjoint_left.mp R X B).elim)
      by_cases E : (V∩S0.past).Nonempty
      · have F0 : ¬(V∩S0.future).Nonempty := by
          intro G
          obtain ⟨x,_,XP,XF⟩ := C S0.past S0.future S0.past_open S0.future_open cov E G
          exact Set.disjoint_left.mp S0.disjoint XP XF
        have Vp : V⊆S0.past := fun x X=>(cov X).resolve_right (fun Y=>F0 ⟨x,X,Y⟩)
        exact Or.inl ⟨Filter.mem_of_superset VG (image_mono Vp),Z⟩
      · have Vf : V⊆S0.future := fun x X=>(cov X).resolve_left (fun Y=>E ⟨x,X,Y⟩)
        exact Or.inr ⟨Filter.mem_of_superset VG (image_mono Vf),Z⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_missing_its_own_old_cut_closure_pays_a_true_connected_cut_free_germ
#print axioms EMClassification.ClassificationInput.actualS1_true_old_sign_bands_partition_the_complement_of_the_same_labelled_old_cut
