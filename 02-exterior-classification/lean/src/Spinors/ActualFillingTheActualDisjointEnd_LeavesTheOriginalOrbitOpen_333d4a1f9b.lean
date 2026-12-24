import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Sets.Opens

/-! The finite end filling uses only the literal old carrier and one
new point for each prescribed end. This module constructs the filled
topology, its genuine original open chart, and the genuine cap charts.
The cap overlaps are precisely the input open ends, not abstractly
chosen contractible neighborhoods. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Function Topology
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000

variable {X I B : Type*} [TopologicalSpace X] [TopologicalSpace B]

structure ActualSpinOriginalEndFilling (X I B : Type*) [TopologicalSpace X] [TopologicalSpace B] where
  point : B
  tails : I → TopologicalSpace.Opens X
  polar : ∀ i,(tails i) ≃ₜ ({point}ᶜ : Set B)
  disjoint : Pairwise (fun i j=>Disjoint (tails i : Set X) (tails j : Set X))

namespace ActualSpinOriginalEndFilling
variable (D : ActualSpinOriginalEndFilling X I B)

def Carrier (_ : ActualSpinOriginalEndFilling X I B) := X ⊕ I

def old (x : X) : D.Carrier := Sum.inl x

def added (i : I) : D.Carrier := Sum.inr i

def cap (i : I) (b : B) : D.Carrier := by
  classical
  exact if h : b=D.point then D.added i else
    D.old ((D.polar i).symm ⟨b,by simpa only [mem_compl_iff,mem_singleton_iff] using h⟩).val

theorem old_injective : Injective D.old := fun _ _ h=>Sum.inl.inj h

theorem added_injective : Injective D.added := fun _ _ h=>Sum.inr.inj h

theorem old_ne_added (x : X) (i : I) : D.old x≠D.added i := by
  intro h
  cases h

theorem cap_center (i : I) : D.cap i D.point=D.added i := by
  unfold cap
  exact dite_eq_left rfl

theorem cap_off_center (i : I) (b : ({D.point}ᶜ : Set B)) :
    D.cap i b.val=D.old ((D.polar i).symm b).val := by
  have nb : b.val≠D.point := by simpa only [mem_compl_iff,mem_singleton_iff] using b.property
  unfold cap
  rw [dite_eq_right nb]

theorem cap_on_actual_end (i : I) (x : D.tails i) :
    D.cap i (D.polar i x).val=D.old x.val := by
  rw [D.cap_off_center i (D.polar i x), (D.polar i).symm_apply_apply]

theorem cap_eq_old (i : I) (b : B) (x : X) :
    D.cap i b=D.old x ↔ ∃y : D.tails i,y.val=x ∧ (D.polar i y).val=b := by
  constructor
  · intro e
    by_cases bp : b=D.point
    · rw [bp,D.cap_center] at e
      exact (D.old_ne_added x i e.symm).elim
    · let v : ({D.point}ᶜ : Set B) := ⟨b,by simpa only [mem_compl_iff,mem_singleton_iff] using bp⟩
      have old : D.old ((D.polar i).symm v).val=D.old x := (D.cap_off_center i v).symm.trans e
      exact ⟨(D.polar i).symm v,D.old_injective old,
        congrArg Subtype.val ((D.polar i).apply_symm_apply v)⟩
  · rintro ⟨y,rfl,rfl⟩
    exact D.cap_on_actual_end i y

theorem cap_eq_added (i j : I) (b : B) :
    D.cap i b=D.added j ↔ b=D.point ∧ i=j := by
  by_cases h : b=D.point
  · rw [h,D.cap_center]
    exact ⟨fun e=>⟨rfl,D.added_injective e⟩, fun e=>congrArg D.added e.2⟩
  · let v : ({D.point}ᶜ : Set B) := ⟨b,by simpa only [mem_compl_iff,mem_singleton_iff] using h⟩
    exact ⟨fun e=>(D.old_ne_added _ _ ((D.cap_off_center i v).symm.trans e)).elim,
      fun e=>(h e.1).elim⟩

theorem cap_injective (i : I) : Injective (D.cap i) := by
  intro a b h
  by_cases ha : a=D.point
  · have e : D.cap i b=D.added i := h.symm.trans (ha.symm ▸ D.cap_center i)
    exact ha.trans ((D.cap_eq_added i i b).mp e).1.symm
  · by_cases hb : b=D.point
    · have e : D.cap i a=D.added i := h.trans (hb.symm ▸ D.cap_center i)
      exact ((D.cap_eq_added i i a).mp e).1.trans hb.symm
    · let α : ({D.point}ᶜ : Set B) := ⟨a,by simpa only [mem_compl_iff,mem_singleton_iff] using ha⟩
      let β : ({D.point}ᶜ : Set B) := ⟨b,by simpa only [mem_compl_iff,mem_singleton_iff] using hb⟩
      have e : ((D.polar i).symm α).val=((D.polar i).symm β).val :=
        D.old_injective ((D.cap_off_center i α).symm.trans (h.trans (D.cap_off_center i β)))
      exact congrArg Subtype.val ((D.polar i).symm.injective (Subtype.ext e))

theorem distinct_caps_disjoint {i j : I} (ne : i≠j) : Disjoint (range (D.cap i)) (range (D.cap j)) := by
  rw [Set.disjoint_left]
  intro x hx hy
  obtain ⟨a,ea⟩:=hx
  obtain ⟨b,eb⟩:=hy
  cases x with
  | inl x =>
    obtain ⟨v,vx,_⟩:=(D.cap_eq_old i a x).mp ea
    obtain ⟨w,wx,_⟩:=(D.cap_eq_old j b x).mp eb
    exact (Set.disjoint_left.mp (D.disjoint ne)) (vx ▸ v.property) (wx ▸ w.property)
  | inr k =>
    exact ne (((D.cap_eq_added i k a).mp ea).2.trans ((D.cap_eq_added j k b).mp eb).2.symm)

private theorem open_preimage_sUnion {Y Z : Type*} [TopologicalSpace Y] (f : Y→Z) (U : Set (Set Z))
    (h : ∀ s∈U,IsOpen (f ⁻¹' s)) : IsOpen (f ⁻¹' ⋃₀ U) := by
  have eq : f ⁻¹' ⋃₀ U = ⋃₀ ((fun s=>f ⁻¹' s) '' U) := by
    ext y
    constructor
    · rintro ⟨s,hs,hy⟩
      exact ⟨f ⁻¹' s,⟨s,hs,rfl⟩,hy⟩
    · rintro ⟨_,⟨s,hs,rfl⟩,hy⟩
      exact ⟨s,hs,hy⟩
  rw [eq]
  apply isOpen_sUnion
  rintro _ ⟨s,hs,rfl⟩
  exact h s hs

instance filledTopology : TopologicalSpace D.Carrier where
  IsOpen s := IsOpen (D.old ⁻¹' s) ∧ ∀i,IsOpen (D.cap i ⁻¹' s)
  isOpen_univ := by
    simp only [preimage_univ]
    exact ⟨isOpen_univ,fun _=>isOpen_univ⟩
  isOpen_inter s t a b := by
    simp only [preimage_inter]
    exact ⟨a.1.inter b.1,fun i=>(a.2 i).inter (b.2 i)⟩
  isOpen_sUnion U h :=
    ⟨open_preimage_sUnion D.old U (fun s hs=>(h s hs).1),
      fun i=>open_preimage_sUnion (D.cap i) U (fun s hs=>(h s hs).2 i)⟩

theorem filled_open_iff (s : Set D.Carrier) :
    IsOpen s ↔ IsOpen (D.old ⁻¹' s) ∧ ∀i,IsOpen (D.cap i ⁻¹' s) := Iff.rfl

theorem old_continuous : Continuous D.old :=
  continuous_def.mpr fun s h=>((D.filled_open_iff s).mp h).1

theorem cap_continuous (i : I) : Continuous (D.cap i) :=
  continuous_def.mpr fun s h=>((D.filled_open_iff s).mp h).2 i

theorem actual_overlap (i : I) :
    range D.old ∩ range (D.cap i)=D.old '' (D.tails i : Set X) := by
  ext z
  constructor
  · rintro ⟨⟨x,rfl⟩,⟨b,e⟩⟩
    obtain ⟨y,yx,_⟩:=(D.cap_eq_old i b x).mp e
    exact ⟨y.val,y.property,congrArg D.old yx⟩
  · rintro ⟨x,hx,rfl⟩
    let y : D.tails i := ⟨x,hx⟩
    exact ⟨⟨x,rfl⟩,⟨(D.polar i y).val,D.cap_on_actual_end i y⟩⟩

theorem covers_entire_carrier (z : D.Carrier) :
    z∈range D.old ∨ ∃i,z∈range (D.cap i) := by
  cases z with
  | inl x => exact Or.inl ⟨x,rfl⟩
  | inr i => exact Or.inr ⟨i,D.point,D.cap_center i⟩

variable [T1Space B]

theorem old_openEmbedding : IsOpenEmbedding D.old := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap D.old_continuous D.old_injective ?_
  intro s hs
  apply (D.filled_open_iff _).mpr
  constructor
  · rw [D.old_injective.preimage_image]
    exact hs
  · intro i
    let W : Set (D.tails i) := Subtype.val ⁻¹' s
    let v : ({D.point}ᶜ : Set B)→B := Subtype.val
    have eq : D.cap i ⁻¹' (D.old '' s)=v '' ((D.polar i) '' W) := by
      ext b
      constructor
      · rintro ⟨x,hx,e⟩
        obtain ⟨y,yx,yb⟩:=(D.cap_eq_old i b x).mp e.symm
        have hy : y∈W := by change y.val∈s; rwa [yx]
        exact ⟨D.polar i y,⟨y,hy,rfl⟩,yb⟩
      · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
        exact ⟨y.val,hy,(D.cap_on_actual_end i y).symm⟩
    rw [eq]
    have openv : IsOpenEmbedding v := (isOpen_compl_singleton (x:=D.point)).isOpenEmbedding_subtypeVal
    exact openv.isOpenMap _ ((D.polar i).isOpenMap _ (hs.preimage continuous_subtype_val))

theorem cap_openEmbedding (i : I) : IsOpenEmbedding (D.cap i) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (D.cap_continuous i) (D.cap_injective i) ?_
  intro s hs
  apply (D.filled_open_iff _).mpr
  constructor
  · let W : Set ({D.point}ᶜ : Set B) := Subtype.val ⁻¹' s
    let v : D.tails i→X := Subtype.val
    have eq : D.old ⁻¹' (D.cap i '' s)=v '' ((D.polar i).symm '' W) := by
      ext x
      constructor
      · rintro ⟨b,hb,e⟩
        obtain ⟨y,yx,yb⟩:=(D.cap_eq_old i b x).mp e
        have hy : D.polar i y∈W := by change (D.polar i y).val∈s; rwa [yb]
        exact ⟨y,⟨D.polar i y,hy,(D.polar i).symm_apply_apply y⟩,yx⟩
      · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
        exact ⟨y.val,hy,D.cap_off_center i y⟩
    rw [eq]
    exact (D.tails i).isOpen.isOpenEmbedding_subtypeVal.isOpenMap _
      ((D.polar i).symm.isOpenMap _ (hs.preimage continuous_subtype_val))
  · intro j
    by_cases e : j=i
    · subst j
      rw [(D.cap_injective i).preimage_image]
      exact hs
    · have eq : D.cap j ⁻¹' (D.cap i '' s)=∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro y hy
        obtain ⟨b,_,hb⟩:=hy
        exact (Set.disjoint_left.mp (D.distinct_caps_disjoint e)) (mem_range_self y) ⟨b,hb⟩
      rw [eq]
      exact isOpen_empty

end ActualSpinOriginalEndFilling

#print axioms ActualSpinOriginalEndFilling.actual_overlap
#print axioms ActualSpinOriginalEndFilling.covers_entire_carrier
#print axioms ActualSpinOriginalEndFilling.old_openEmbedding
#print axioms ActualSpinOriginalEndFilling.cap_openEmbedding
end
end EMClassification.Tod3.SpinObstruction
