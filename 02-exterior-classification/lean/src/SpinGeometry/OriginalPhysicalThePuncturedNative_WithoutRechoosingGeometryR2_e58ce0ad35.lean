import C30RSeatSpin.OriginalPhysicalTheSameNativeTreeCotreeCutHasItsActualThreeQuarterLevelAndOnlyItsOwnPhysicalEdgeContactsR2

/-! The existing radial link is the genuine geometric complex of those
old simplices that can take the given original vertex as one more
label. We keep its actual points and the parent barycentric writer. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Filter Metric Topology
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false
universe u
variable {X K : Type u} [TopologicalSpace X]
namespace ActualOriginalAngularFiniteSimplicialRealization
variable (R : ActualOriginalAngularFiniteSimplicialRealization K X)

def actualNativeOriginalVertexLinkComplex (v : R.ActiveVertex) : Set (Set K) :=
  {s | v.val∉s ∧ insert v.val s∈R.complex}

private theorem actual_native_original_vertex_link_complex_is_subcomplex (v : R.ActiveVertex)
    {s : Set K} (hs : s∈R.actualNativeOriginalVertexLinkComplex v) :
    s∈R.complex := R.everyFacePresent _ hs.2 _ (subset_insert _ _)

theorem the_exact_native_vertex_link_has_its_own_realization_in_the_same_labels_and_same_physical_weights
    (v : R.ActiveVertex) :
    ∃ L : ActualOriginalAngularFiniteSimplicialRealization K (R.nativeOriginalLink v),
      L.complex=R.actualNativeOriginalVertexLinkComplex v ∧
        ∀ x,(L.sameCarrier x).val=(R.sameCarrier x.val).val := by
  classical
  letI : Finite K := R.labelsFinite
  letI : Fintype K := Fintype.ofFinite K
  let C := R.actualNativeOriginalVertexLinkComplex v
  let A := ⋃s∈C,actualNativeAngularCoordinateSimplex s
  let w (x : X) := (R.sameCarrier x).val
  have exactRange : range (fun x : ↥(R.nativeOriginalLink v)=>w x.val)=A := by
    ext q
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨axis,s,inR,atV,atX⟩ := x.property
      let t := s \ {v.val}
      have st : insert v.val t=s := by
        ext i
        constructor
        · rintro (rfl|h)
          · exact atV
          · exact h.1
        · intro h
          by_cases isV : i=v.val
          · exact Or.inl isV
          · exact Or.inr ⟨h,isV⟩
      have tC : t∈C := ⟨fun h=>h.2 rfl,st.symm ▸ inR⟩
      have d := ActualNativeAngularTreeCotree.nativeCutWeight_data (R:=R) atX
      have full : w x.val∈actualNativeAngularCoordinateSimplex t := by
        apply (Set.ext_iff.mp
          (the_standard_same_label_angular_simplex_has_exactly_its_nonnegative_unit_weights_and_its_written_support t)
          (w x.val)).2
        refine ⟨d.1,d.2.1,?_⟩
        intro i no
        by_cases a : i=v.val
        · change w x.val i=0
          rw [a]
          exact axis
        · exact d.2.2 i (fun p=>no ⟨p,a⟩)
      exact mem_iUnion.mpr ⟨t,mem_iUnion.mpr ⟨tC,full⟩⟩
    · intro qa
      obtain ⟨s,hs⟩ := mem_iUnion.mp qa
      obtain ⟨sC,qs⟩ := mem_iUnion.mp hs
      have sR := R.actual_native_original_vertex_link_complex_is_subcomplex v sC
      let z : ⋃t∈R.complex,actualNativeAngularCoordinateSimplex t :=
        ⟨q,mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨sR,qs⟩⟩⟩
      let x := R.sameCarrier.symm z
      have read : w x=q := by
        change (R.sameCarrier (R.sameCarrier.symm z)).val=q
        rw [R.sameCarrier.apply_symm_apply]
      have xlink : x∈R.nativeOriginalLink v := by
        have d := (Set.ext_iff.mp
          (the_standard_same_label_angular_simplex_has_exactly_its_nonnegative_unit_weights_and_its_written_support s) q).1 qs
        refine ⟨?_,insert v.val s,sC.2,Or.inl rfl,?_⟩
        · change w x v.val=0
          rw [read]
          exact d.2.2 v.val sC.1
        · change w x∈actualNativeAngularCoordinateSimplex (insert v.val s)
          rw [read]
          exact convexHull_mono (image_mono (subset_insert _ _)) qs
      exact ⟨⟨x,xlink⟩,read⟩
  let F := Equiv.ofInjective (fun x : ↥(R.nativeOriginalLink v)=>w x.val)
    (fun x y xy=>Subtype.ext (R.sameCarrier.injective (Subtype.ext xy)))
  have Fc : Continuous F :=
    (continuous_subtype_val.comp (R.sameCarrier.continuous.comp continuous_subtype_val)).subtype_mk _
  let L (x : ↥(R.nativeOriginalLink v)) : ↥A := Homeomorph.setCongr exactRange (F x)
  let B (z : ↥A) : ⋃s∈R.complex,actualNativeAngularCoordinateSimplex s := ⟨z.val,by
    obtain ⟨s,hs⟩ := mem_iUnion.mp z.property
    obtain ⟨sC,qs⟩ := mem_iUnion.mp hs
    exact mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨R.actual_native_original_vertex_link_complex_is_subcomplex v sC,qs⟩⟩⟩
  have back (z : ↥A) : R.sameCarrier.symm (B z)∈R.nativeOriginalLink v := by
    have q : z.val∈range (fun x : ↥(R.nativeOriginalLink v)=>w x.val) := exactRange.symm ▸ z.property
    obtain ⟨x,eq⟩ := q
    have right : B z=R.sameCarrier x.val := Subtype.ext eq.symm
    rw [right,R.sameCarrier.symm_apply_apply]
    exact x.property
  let E : ↥(R.nativeOriginalLink v)≃ₜ ↥A := {
    toFun := L
    invFun := fun z=>⟨R.sameCarrier.symm (B z),back z⟩
    left_inv := fun x=>by
      apply Subtype.ext
      change R.sameCarrier.symm (B (L x))=x.val
      have bx : B (L x)=R.sameCarrier x.val := Subtype.ext rfl
      rw [bx,R.sameCarrier.symm_apply_apply]
    right_inv := fun z=>by
      apply Subtype.ext
      change (R.sameCarrier (R.sameCarrier.symm (B z))).val=z.val
      rw [R.sameCarrier.apply_symm_apply]
    continuous_toFun := (Homeomorph.setCongr exactRange).continuous.comp Fc
    continuous_invFun := (R.sameCarrier.symm.continuous.comp
      (continuous_subtype_val.subtype_mk _)).subtype_mk _ }
  refine ⟨⟨R.labelsFinite,C,R.finiteComplex.subset
    (fun _ sC=>R.actual_native_original_vertex_link_complex_is_subcomplex v sC),?_ ,?_ ,E,R.exactCommonFace⟩,
    rfl,fun _=>rfl⟩
  · intro s hs t sub
    exact ⟨fun h=>hs.1 (sub h),R.everyFacePresent _ hs.2 _
      (insert_subset_insert fun _ h=>sub h)⟩
  · intro s hs
    exact R.atMostTwoDimensional s (R.actual_native_original_vertex_link_complex_is_subcomplex v hs)

end ActualOriginalAngularFiniteSimplicialRealization
#print axioms ActualOriginalAngularFiniteSimplicialRealization.the_exact_native_vertex_link_has_its_own_realization_in_the_same_labels_and_same_physical_weights
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
