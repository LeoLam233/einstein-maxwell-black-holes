import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Sets.Opens

/-! A finite-gravity end has a real angular face, not a point cap.
Attach each given closed angular face to the original orbit along its
own true open positive collar. Distinct original ends are not merged.
This supplies the actual relative topology for the signed-height
double; no comparison of a raw zero-time angle at radius zero is made. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Topology
open scoped Topology
noncomputable section
set_option autoImplicit false

structure ActualSpinOriginalFiniteFaceAttachment
    (X I : Type*) (B : I→Type*) [TopologicalSpace X] [∀i,TopologicalSpace (B i)] where
  face : ∀i,Set (B i)
  closedFace : ∀i,IsClosed (face i)
  tails : I→TopologicalSpace.Opens X
  positive : ∀i,(tails i)≃ₜ ((face i)ᶜ : Set (B i))
  disjoint : Pairwise (fun i j=>Disjoint (tails i : Set X) (tails j : Set X))

namespace ActualSpinOriginalFiniteFaceAttachment
variable {X I : Type*} {B : I→Type*} [TopologicalSpace X] [∀i,TopologicalSpace (B i)]
  (D : ActualSpinOriginalFiniteFaceAttachment X I B)

def Carrier (_ : ActualSpinOriginalFiniteFaceAttachment X I B)
    (face : ∀i,Set (B i)) := X ⊕ (Σ i,↥(face i))

abbrev Space := D.Carrier D.face

def old (x : X) : D.Space := .inl x
def added (z : Σ i,↥(D.face i)) : D.Space := .inr z

def collar (i : I) (x : B i) : D.Space := by
  classical
  exact if h : x∈D.face i then D.added ⟨i,⟨x,h⟩⟩
    else D.old ((D.positive i).symm ⟨x,h⟩).val

theorem old_injective : Injective D.old := fun _ _ h=>Sum.inl.inj h

theorem collar_on_seam (i : I) (x : ↥(D.face i)) :
    D.collar i x.val=D.added ⟨i,x⟩ := by
  unfold collar
  rw [dif_pos x.property]

theorem collar_on_positive (i : I) (x : ↥((D.face i)ᶜ : Set (B i))) :
    D.collar i x.val=D.old ((D.positive i).symm x).val := by
  unfold collar
  rw [dif_neg x.property]

theorem collar_reads_same_old_point (i : I) (x : D.tails i) :
    D.collar i (D.positive i x).val=D.old x.val := by
  rw [D.collar_on_positive i (D.positive i x),(D.positive i).symm_apply_apply]

theorem collar_eq_old (i : I) (y : B i) (x : X) :
    D.collar i y=D.old x ↔ ∃q : D.tails i,q.val=x ∧ (D.positive i q).val=y := by
  constructor
  · intro e
    by_cases h : y∈D.face i
    · have z := D.collar_on_seam i ⟨y,h⟩
      change D.collar i y=_ at z
      rw [z] at e
      change (Sum.inr _ : D.Space)=Sum.inl _ at e
      cases e
    · let y' : ↥((D.face i)ᶜ : Set (B i)) := ⟨y,h⟩
      have a : D.old ((D.positive i).symm y').val=D.old x :=
        (D.collar_on_positive i y').symm.trans e
      exact ⟨(D.positive i).symm y',D.old_injective a,
        congrArg Subtype.val ((D.positive i).apply_symm_apply y')⟩
  · rintro ⟨q,rfl,rfl⟩
    exact D.collar_reads_same_old_point i q

theorem collar_reads_new_label (i : I) (y : B i) (z : Σ j,↥(D.face j))
    (e : D.collar i y=D.added z) : i=z.1 := by
  by_cases h : y∈D.face i
  · have v : D.collar i y=D.added ⟨i,⟨y,h⟩⟩ := D.collar_on_seam i ⟨y,h⟩
    rw [v] at e
    exact congrArg Sigma.fst (Sum.inr.inj e)
  · have v := D.collar_on_positive i (⟨y,h⟩ : ↥((D.face i)ᶜ : Set (B i)))
    change D.collar i y=_ at v
    rw [v] at e
    cases e

theorem collar_injective (i : I) : Injective (D.collar i) := by
  intro a b e
  by_cases ha : a∈D.face i
  · have ea : D.collar i a=D.added ⟨i,⟨a,ha⟩⟩ := D.collar_on_seam i ⟨a,ha⟩
    by_cases hb : b∈D.face i
    · have eb : D.collar i b=D.added ⟨i,⟨b,hb⟩⟩ := D.collar_on_seam i ⟨b,hb⟩
      rw [ea,eb] at e
      have S : (⟨i,⟨a,ha⟩⟩ : Σ j,↥(D.face j))=⟨i,⟨b,hb⟩⟩ := Sum.inr.inj e
      exact congrArg Subtype.val (eq_of_heq (Sigma.mk.inj S).2)
    · have eb := D.collar_on_positive i (⟨b,hb⟩ : ↥((D.face i)ᶜ : Set (B i)))
      change D.collar i b=_ at eb
      rw [ea,eb] at e
      cases e
  · have ea := D.collar_on_positive i (⟨a,ha⟩ : ↥((D.face i)ᶜ : Set (B i)))
    change D.collar i a=_ at ea
    by_cases hb : b∈D.face i
    · have eb : D.collar i b=D.added ⟨i,⟨b,hb⟩⟩ := D.collar_on_seam i ⟨b,hb⟩
      rw [ea,eb] at e
      cases e
    · let α : ↥((D.face i)ᶜ : Set (B i)) := ⟨a,ha⟩
      let β : ↥((D.face i)ᶜ : Set (B i)) := ⟨b,hb⟩
      have E : ((D.positive i).symm α).val=((D.positive i).symm β).val :=
        D.old_injective ((D.collar_on_positive i α).symm.trans (e.trans (D.collar_on_positive i β)))
      exact congrArg Subtype.val ((D.positive i).symm.injective (Subtype.ext E))

theorem distinct_collar_ranges {i j : I} (ne : i≠j) :
    Disjoint (range (D.collar i)) (range (D.collar j)) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨a,ea⟩ ⟨b,eb⟩
  cases z with
  | inl x =>
    obtain ⟨v,vx,_⟩ := (D.collar_eq_old i a x).mp ea
    obtain ⟨w,wx,_⟩ := (D.collar_eq_old j b x).mp eb
    exact (Set.disjoint_left.mp (D.disjoint ne)) (vx ▸ v.property) (wx ▸ w.property)
  | inr z =>
    exact ne ((D.collar_reads_new_label i a z ea).trans (D.collar_reads_new_label j b z eb).symm)

private theorem actual_closed_face_open_preimage_sUnion
    {Y Z : Type*} [TopologicalSpace Y] (f : Y→Z) (U : Set (Set Z))
    (h : ∀ s∈U,IsOpen (f ⁻¹' s)) : IsOpen (f ⁻¹' ⋃₀ U) := by
  have e : f ⁻¹' ⋃₀ U=⋃₀ ((fun s=>f ⁻¹' s) '' U) := by
    ext y
    constructor
    · rintro ⟨s,hs,hy⟩
      exact ⟨f ⁻¹' s,⟨s,hs,rfl⟩,hy⟩
    · rintro ⟨_,⟨s,hs,rfl⟩,hy⟩
      exact ⟨s,hs,hy⟩
  rw [e]
  apply isOpen_sUnion
  rintro _ ⟨s,hs,rfl⟩
  exact h s hs

instance physicalFaceTopology : TopologicalSpace D.Space where
  IsOpen s := IsOpen (D.old ⁻¹' s) ∧ ∀i,IsOpen (D.collar i ⁻¹' s)
  isOpen_univ := by simp only [preimage_univ]; exact ⟨isOpen_univ,fun _=>isOpen_univ⟩
  isOpen_inter s t a b := by
    simp only [preimage_inter]
    exact ⟨a.1.inter b.1,fun i=>(a.2 i).inter (b.2 i)⟩
  isOpen_sUnion U h :=
    ⟨actual_closed_face_open_preimage_sUnion D.old U (fun s hs=>(h s hs).1),
      fun i=>actual_closed_face_open_preimage_sUnion (D.collar i) U (fun s hs=>(h s hs).2 i)⟩

theorem physical_face_open_iff (s : Set D.Space) :
    IsOpen s ↔ IsOpen (D.old ⁻¹' s) ∧ ∀i,IsOpen (D.collar i ⁻¹' s) := Iff.rfl

theorem old_continuous : Continuous D.old :=
  continuous_def.mpr fun s h=>((D.physical_face_open_iff s).mp h).1

theorem collar_continuous (i : I) : Continuous (D.collar i) :=
  continuous_def.mpr fun s h=>((D.physical_face_open_iff s).mp h).2 i

theorem whole_actual_carrier_is_covered (x : D.Space) :
    x∈range D.old ∨ ∃i,x∈range (D.collar i) := by
  cases x with
  | inl x => exact Or.inl ⟨x,rfl⟩
  | inr z => exact Or.inr ⟨z.1,z.2.val,D.collar_on_seam z.1 z.2⟩

theorem same_physical_positive_overlap (i : I) :
    range D.old∩range (D.collar i)=D.old '' (D.tails i : Set X) := by
  ext z
  constructor
  · rintro ⟨⟨x,rfl⟩,⟨b,e⟩⟩
    obtain ⟨y,yx,_⟩ := (D.collar_eq_old i b x).mp e
    exact ⟨y.val,y.property,congrArg D.old yx⟩
  · rintro ⟨x,hx,rfl⟩
    let y : D.tails i := ⟨x,hx⟩
    exact ⟨⟨x,rfl⟩,⟨(D.positive i y).val,D.collar_reads_same_old_point i y⟩⟩

theorem old_openEmbedding : IsOpenEmbedding D.old := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap D.old_continuous D.old_injective ?_
  intro s hs
  apply (D.physical_face_open_iff _).mpr
  constructor
  · rwa [D.old_injective.preimage_image]
  · intro i
    let W : Set (D.tails i) := Subtype.val ⁻¹' s
    let v : ↥((D.face i)ᶜ : Set (B i))→B i := Subtype.val
    have eq : D.collar i ⁻¹' (D.old '' s)=v '' ((D.positive i) '' W) := by
      ext b
      constructor
      · rintro ⟨x,hx,e⟩
        obtain ⟨y,yx,yb⟩ := (D.collar_eq_old i b x).mp e.symm
        have hy : y∈W := by change y.val∈s; rwa [yx]
        exact ⟨D.positive i y,⟨y,hy,rfl⟩,yb⟩
      · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
        exact ⟨y.val,hy,(D.collar_reads_same_old_point i y).symm⟩
    rw [eq]
    exact (D.closedFace i).isOpen_compl.isOpenEmbedding_subtypeVal.isOpenMap _
      ((D.positive i).isOpenMap _ (hs.preimage continuous_subtype_val))

theorem collar_openEmbedding (i : I) : IsOpenEmbedding (D.collar i) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (D.collar_continuous i) (D.collar_injective i) ?_
  intro s hs
  apply (D.physical_face_open_iff _).mpr
  constructor
  · let W : Set ↥((D.face i)ᶜ : Set (B i)) := Subtype.val ⁻¹' s
    let v : D.tails i→X := Subtype.val
    have eq : D.old ⁻¹' (D.collar i '' s)=v '' ((D.positive i).symm '' W) := by
      ext x
      constructor
      · rintro ⟨b,hb,e⟩
        obtain ⟨y,yx,yb⟩ := (D.collar_eq_old i b x).mp e
        have hy : D.positive i y∈W := by change (D.positive i y).val∈s; rwa [yb]
        exact ⟨y,⟨D.positive i y,hy,(D.positive i).symm_apply_apply y⟩,yx⟩
      · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
        exact ⟨y.val,hy,D.collar_on_positive i y⟩
    rw [eq]
    exact (D.tails i).isOpen.isOpenEmbedding_subtypeVal.isOpenMap _
      ((D.positive i).symm.isOpenMap _ (hs.preimage continuous_subtype_val))
  · intro j
    by_cases e : j=i
    · subst j
      rwa [(D.collar_injective i).preimage_image]
    · have eq : D.collar j ⁻¹' (D.collar i '' s)=∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro y hy
        obtain ⟨b,_,hb⟩ := hy
        exact (Set.disjoint_left.mp (D.distinct_collar_ranges e)) (mem_range_self y) ⟨b,hb⟩
      rw [eq]
      exact isOpen_empty

#print axioms ActualSpinOriginalFiniteFaceAttachment.same_physical_positive_overlap
#print axioms ActualSpinOriginalFiniteFaceAttachment.old_openEmbedding
#print axioms ActualSpinOriginalFiniteFaceAttachment.collar_openEmbedding
end ActualSpinOriginalFiniteFaceAttachment
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
