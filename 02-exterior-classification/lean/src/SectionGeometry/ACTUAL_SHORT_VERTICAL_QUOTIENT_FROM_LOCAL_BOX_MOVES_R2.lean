import TOD4_S1_ACTUAL_SHORT_VERTICAL_CLOCK_SETOID

open Set Filter Function Topology
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- The genuine small flow moves make the actual short-time
quotient open; the finite interval (not the untruncated orbit)
then gives its Hausdorff topology. -/
theorem actualS1_same_short_vertical_quotient_is_open_Hausdorff_from_local_boxes
    {M : Type*} [TopologicalSpace M] [T2Space M]
    (U : Set M) (Uo : IsOpen U) (Φ : ℝ×M→M) (C : Continuous Φ)
    (ρ : ℝ) (ρ0 : 0<ρ)
    (zero : ∀ p,Φ (0,p)=p)
    (undo : ∀ t p,Φ (-t,Φ (t,p))=p)
    (compose : ∀ t s p,Φ (s,Φ (t,p))=Φ (t+s,p))
    (short : ∀ a∈U,∀ b∈U,∀ t∈Icc (-(2*ρ)) (2*ρ),Φ (t,a)=b→|t|<ρ)
    (shift : ∀ t∈Icc (-ρ) ρ,∀ a∈U,Φ (t,a)∈U→
      ∃ e : OpenPartialHomeomorph M M,a∈e.source ∧ EqOn e (fun x=>Φ (t,x)) e.source) :
    let S := actualS1ShortVerticalSetoid U Φ ρ ρ0 zero undo compose short
    let p : U→Quotient S := Quotient.mk S
    IsOpenQuotientMap p ∧ T2Space (Quotient S) := by
  dsimp only
  let S := actualS1ShortVerticalSetoid U Φ ρ ρ0 zero undo compose short
  let p : U→Quotient S := Quotient.mk S
  obtain ⟨P,R⟩ := actualS1_short_vertical_setoid_projection_has_same_closed_relation
    U Φ C ρ ρ0 zero undo compose short
  have E : IsOpenQuotientMap p := by
    apply IsOpenQuotientMap.of_isOpenMap_isQuotientMap _ P
    intro A Ao
    apply P.isOpen_preimage.mp
    rw [isOpen_iff_mem_nhds]
    rintro b ⟨a,Aa,E⟩
    obtain ⟨t,T,J⟩ : ∃ t∈Icc (-ρ) ρ,Φ (t,a.val)=b.val := Quotient.exact E
    let V := (Subtype.val : U→M) '' A
    have Vo : IsOpen V := Uo.isOpenMap_subtype_val _ Ao
    obtain ⟨e,Ea,EF⟩ := shift t T a.val a.property (J.symm ▸ b.property)
    have W : IsOpen (e '' (V∩e.source)) :=
      e.isOpen_image_of_subset_source (Vo.inter e.open_source) inter_subset_right
    have BW : b.val∈e '' (V∩e.source) := ⟨a.val,⟨⟨a,Aa,rfl⟩,Ea⟩,(EF Ea).trans J⟩
    have N : ∀ᶠ z in 𝓝 b,z.val∈e '' (V∩e.source) :=
      continuous_subtype_val.continuousAt.tendsto.eventually (W.eventually_mem BW)
    filter_upwards [N] with z Z
    obtain ⟨_,⟨⟨u,U,rfl⟩,Eu⟩,F⟩ := Z
    exact ⟨u,U,Quotient.sound (show S.r u z from ⟨t,T,(EF Eu).symm.trans F⟩)⟩
  exact ⟨E,(t2Space_iff_of_isOpenQuotientMap E).2 R⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_short_vertical_quotient_is_open_Hausdorff_from_local_boxes