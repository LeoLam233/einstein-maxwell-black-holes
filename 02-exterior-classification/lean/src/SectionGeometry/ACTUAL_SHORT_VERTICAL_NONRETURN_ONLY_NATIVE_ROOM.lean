import TOD4_S1_ACTUAL_SHORT_VERTICAL_QUOTIENT_NO_GLOBAL_FLOW

open Set Filter Function Topology
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- The compact no-return argument is internal to the actual native
flow room and its finite time parameter. No extension of the
auxiliary vertical flow outside its physical domain is required. -/
theorem actualS1_same_native_short_room_nonreturn_persists_near_compact_cut
    {M : Type*} [TopologicalSpace M] [T2Space M]
    (W K : Set M) (Wo : IsOpen W) (Kc : IsCompact K) (KW : K⊆W)
    (I : Set ℝ) (Ic : IsCompact I)
    (φ : I×W→M) (C : Continuous φ)
    (none : ∀ (t : I) (a b : W),a.val∈K→b.val∈K→φ (t,a)≠b.val) :
    ∃ U : Set M,IsOpen U ∧ K⊆U ∧ U⊆W ∧
      ∀ (t : I) (a b : W),a.val∈U→b.val∈U→φ (t,a)≠b.val := by
  let _ : CompactSpace I := isCompact_iff_compactSpace.mp Ic
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp Kc
  let f : K→W := fun x=>⟨x.val,KW x.property⟩
  have FC : Continuous f := continuous_subtype_val.subtype_mk _
  let L := range f
  have LC : IsCompact L := isCompact_range FC
  let g : (W×W)×I→M := fun p=>φ (p.2,p.1.1)
  let h : (W×W)×I→M := fun p=>p.1.2.val
  have GC : Continuous g := C.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst))
  have HC : Continuous h := continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
  let R := {p : (W×W)×I|g p=h p}
  let O := (Prod.fst '' R)ᶜ
  have Oo : IsOpen O := (isClosedMap_fst_of_compactSpace _ (isClosed_eq GC HC)).isOpen_compl
  have LO : L×ˢL⊆O := by
    rintro ⟨a,b⟩ ⟨⟨a',rfl⟩,⟨b',rfl⟩⟩ ⟨⟨w,t⟩,H,F⟩
    change w=(f a',f b') at F
    subst w
    exact none t (f a') (f b') a'.property b'.property H
  obtain ⟨A,B,Ao,Bo,LA,LB,AB⟩ := generalized_tube_lemma LC LC Oo LO
  let U := (Subtype.val : W→M) '' (A∩B)
  have Uo : IsOpen U := Wo.isOpenMap_subtype_val _ (Ao.inter Bo)
  have KU : K⊆U := fun x X=>⟨f ⟨x,X⟩,⟨LA ⟨⟨x,X⟩,rfl⟩,LB ⟨⟨x,X⟩,rfl⟩⟩,rfl⟩
  refine ⟨U,Uo,KU,(fun _ W=>by obtain ⟨y,_,rfl⟩:=W; exact y.property),?_⟩
  intro t a b ZA ZB Eq
  have PA : a∈A := by
    obtain ⟨c,C,E⟩ := ZA
    have P : c=a := Subtype.ext E
    exact P ▸ C.1
  have PB : b∈B := by
    obtain ⟨c,C,E⟩ := ZB
    have P : c=b := Subtype.ext E
    exact P ▸ C.2
  have N : (a,b)∈O := AB ⟨PA,PB⟩
  exact N ⟨((a,b),t),Eq,rfl⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_native_short_room_nonreturn_persists_near_compact_cut
