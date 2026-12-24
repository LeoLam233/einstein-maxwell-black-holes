import TOD4_TOD5_S1_ACTUAL_THE_CONSTRUCTED_COMPACT_SECTION_HAS_AN_EXACT_FLOW_BAND_WITH_ITS_ORIGINAL_QUOTIENT_AND_CLOCK_R3
import TOD4_TOD5_S1_ACTUAL_THE_RELATIVE_DOC_BAND_FRONTIER_IS_ONLY_THE_TRUE_TRANSVERSE_RIM_OR_CLOCK_ANNULUS_R3

namespace EMClassification.Tod4
open Set Function Filter Topology
open scoped Topology
noncomputable section

set_option maxHeartbeats 3000000 in
/-- The interior clock band used to return to the open exterior
is open in the actual copied source. Its height is read from the
same compact section, and no visible point can sit over a
collapsed fibre. This is the exact tractable band on which the
new side assignment is made. -/
theorem actualS1_the_true_interior_clock_band_over_the_same_compact_weak_section_is_open_in_the_genuine_visible_source
    {X : Type*} [TopologicalSpace X]
    (U : Set X) (φ : ℝ×X→X) (r : ℝ) (A : ActualS1ShortLocalFlowData U φ r)
    (τ : X→ℝ) (τC : ContinuousOn τ U) (E : Set X) (Eo : IsOpen E) (ρ : ℝ) :
    let T := actualS1ShortLocalFlowSetoid U φ r A
    let p : U→Quotient T := Quotient.mk T
    let D := p '' (Subtype.val ⁻¹' E)
    IsOpenQuotientMap p →
    ∀ W : Set (Quotient T),
      let V := W∩closure D
      ∀ Γ : V→U,Continuous Γ→
        ∃ B : Set U,IsOpen B∧
          (∀ z : U,z∈B↔z.val∈E∧p z∈interior W∧
            ∃ y : V,p z=y.val∧|τ z.val-τ (Γ y).val|<ρ)∧
          (∀ z∈B,p z∈D)∧
          ∃ j : B→V,Continuous j∧(∀ z,(j z).val=p z.val)∧
            Continuous (fun z=>τ z.val.val-τ (Γ (j z)).val) := by
  intro T p D op W V Γ ΓC
  let M : Set U := (Subtype.val : U→X) ⁻¹' E∩p ⁻¹' interior W
  have Mo : IsOpen M :=
    (Eo.preimage continuous_subtype_val).inter (isOpen_interior.preimage op.continuous)
  have pD (z : U) (Z : z.val∈E) : p z∈D := ⟨z,Z,rfl⟩
  let j₀ (z : M) : V := ⟨p z.val,interior_subset z.property.2,subset_closure (pD z.val z.property.1)⟩
  have jc : Continuous j₀ := (op.continuous.comp continuous_subtype_val).subtype_mk _
  let τU : U→ℝ := τ∘Subtype.val
  have tc : Continuous τU := continuousOn_iff_continuous_domRestrict.mp τC
  let s (z : M) := τU z.val-τU (Γ (j₀ z))
  have sC : Continuous s :=
    (tc.comp continuous_subtype_val).sub (tc.comp (ΓC.comp jc))
  let I := s ⁻¹' Ioo (-ρ) ρ
  let B := (Subtype.val : M→U) '' I
  have Bo : IsOpen B := (Mo.isOpenMap_subtype_val _ (isOpen_Ioo.preimage sC))
  have BM : B⊆M := by
    intro a A
    obtain ⟨z,_,za⟩ := A
    exact za ▸ z.property
  have exactB (z : U) : z∈B↔z.val∈E∧p z∈interior W∧
      ∃ y : V,p z=y.val∧|τ z.val-τ (Γ y).val|<ρ := by
    constructor
    · rintro ⟨w,W',rfl⟩
      exact ⟨w.property.1,w.property.2,j₀ w,rfl,abs_lt.mpr W'⟩
    · rintro ⟨E',I',y,Y,t⟩
      let w : M := ⟨z,E',I'⟩
      have jE : j₀ w=y := Subtype.ext Y
      refine ⟨w,?_ ,rfl⟩
      change (τ z.val-τ (Γ (j₀ w)).val)∈Ioo (-ρ) ρ
      rw [jE]
      exact abs_lt.mp t
  let j : B→V := j₀∘(fun z : B=>(⟨z.val,BM z.property⟩ : M))
  have jC : Continuous j := jc.comp (continuous_subtype_val.subtype_mk _)
  exact ⟨B,Bo,exactB,(fun z Z=>pD z (BM Z).1),j,jC,fun _=>rfl,
    (tc.comp continuous_subtype_val).sub (tc.comp (ΓC.comp jC))⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_the_true_interior_clock_band_over_the_same_compact_weak_section_is_open_in_the_genuine_visible_source
