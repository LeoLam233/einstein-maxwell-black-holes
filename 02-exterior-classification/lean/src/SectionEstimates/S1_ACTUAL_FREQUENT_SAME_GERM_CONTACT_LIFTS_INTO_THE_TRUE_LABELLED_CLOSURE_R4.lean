import TOD4_TOD5_S1_ACTUAL_LABELLED_CLOSURE_RECOVERS_FREQUENT_SAME_ORIGINAL_GERM_CONTACT_R2
import TOD6_HORIZON_ACTUAL_SEPARATED_ACTUAL_ALL_CLOSURE_ATLAS_WINDOW

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

/-- Frequent contact in the actual original germ characterizes
closure of the lifted subset in the genuine labelled space.
The reverse implication uses the persistent same branch
section, not a choice of a label for arbitrary nearby points. -/
theorem ClassificationInput.actualS1_same_frequent_germ_contact_iff_true_labelled_closure
    (H : ClassificationInput (M:=M) (S:=S)) (C : Set H.outside) (l : ActualS1OriginalLabel H) :
    l∈closure (actualS1OriginalInteriorLabels H C) ↔
      ∃ᶠ q in l.germ,q∈(Subtype.val : H.outside→M) '' C := by
  refine ⟨H.actualS1_labelled_closure_forces_frequent_same_original_germ_contact C l,?_⟩
  intro h
  obtain ⟨A⟩ := H.original_exterior_actual_atlas_window_at_all_closure
    (original_actual_side_germ_base_point_in_exterior_closure H.outside l)
  obtain ⟨B,V,W⟩ := A.pairing l.point A.center
  have lift (K : Set M) (BK : ∀ q∈A.U,K∈originalExteriorSideLabels H.outside q)
      (cl : l.point∈closure K) (F : l.germ=𝓝[K] l.point) :
      l∈closure (actualS1OriginalInteriorLabels H C) := by
    let K0 := closure K ∩ A.U
    let x : K0 := ⟨l.point,cl,A.center⟩
    let V := fun q (Q : q∈K0)=>BK q Q.2
    let f := OriginalExteriorSideGerm.sideSection K A.U V
    have fc : Continuous f := OriginalExteriorSideGerm.section_continuous K A.U V
    have fx : f x=l := original_exterior_side_germs_eq_on_point_and_filter _ _ rfl F.symm
    apply mem_closure_iff_nhds.mpr
    intro D DN
    have E : f ⁻¹' D∈𝓝 x := fc.continuousAt.tendsto (by rwa [fx])
    obtain ⟨D0,DS,Do,DX⟩ := _root_.mem_nhds_iff.mp E
    obtain ⟨U,Uo,Eq⟩ := Topology.IsEmbedding.subtypeVal.isInducing.isOpen_iff.mp Do
    have U0 : l.point∈U := by
      change x.val∈U
      rw [←Eq] at DX
      exact DX
    have UN : U∈𝓝 l.point := Uo.mem_nhds U0
    have UP : ∀ (y : K0),y.val∈U→f y∈D := by
      intro y Y
      apply DS
      rw [←Eq]
      exact Y
    have K0G : ∀ᶠ q in l.germ,q∈K∩A.U ∧ q∈U := by
      rw [F]
      have S : ∀ᶠ q in 𝓝[K] l.point,q∈K := self_mem_nhdsWithin
      have T : ∀ᶠ q in 𝓝[K] l.point,q∈A.U := nhdsWithin_le_nhds (A.openU.mem_nhds A.center)
      have R : ∀ᶠ q in 𝓝[K] l.point,q∈U := nhdsWithin_le_nhds UN
      exact (S.and T).and R
    obtain ⟨y,YC,⟨Y,YU⟩,M⟩ := (h.and_eventually K0G).exists
    let y' : K0 := ⟨y,subset_closure Y,YU⟩
    refine ⟨f y',UP y' ?_,?_⟩
    · exact M
    · exact YC
  rcases original_local_exterior_any_label_equals_one_of_two_actual_germs H.outside l.point B l rfl with
    ⟨cl,F⟩|⟨cl,F⟩
  · rw [V] at cl F
    refine lift A.V (fun q Q=>?_) cl F
    obtain ⟨J,K,_⟩ := A.pairing q Q
    exact ⟨J,Or.inl K.symm⟩
  · rw [W] at cl F
    refine lift A.W (fun q Q=>?_) cl F
    obtain ⟨J,_,K⟩ := A.pairing q Q
    exact ⟨J,Or.inr K.symm⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_frequent_germ_contact_iff_true_labelled_closure
