import TOD4_TOD5_S1_ACTUAL_THE_TRUE_SHORT_FLOW_CLASS_AND_ITS_CLOCK_RECOVER_THE_SAME_RETAINED_OLD_ANCHOR_IN_EVERY_RECEIVING_RECTANGLE
import TOD4_TOD5_S1_ACTUAL_THE_GENUINE_COMPACT_WEAK_HEIGHT_HAS_A_COMMON_BAND_INSIDE_ONE_OF_ITS_TRUE_LARGER_ROOMS

namespace EMClassification.Tod4
open Set Function Filter Topology
open scoped Topology
noncomputable section

set_option maxHeartbeats 2900000 in
/-- A common thin interval staying in the real copied source
turns the true compact section into its exact vertical band.
The band is embedded and is exactly the preimage of the compact
base with the stated original clock difference. The proof
identifies points by original quotient and clock, never by
their possibly coincident ambient projection. -/
theorem actualS1_the_same_true_compact_short_section_defines_the_exact_closed_clock_band_in_its_own_labelled_source
    {X : Type*} [TopologicalSpace X] [T2Space X]
    (U : Set X) (φ : ℝ×X→X) (r : ℝ) (A : ActualS1ShortLocalFlowData U φ r)
    (τ : X→ℝ) (clk : ∀ x∈U,∀ t∈Icc (-r) r,τ (φ (t,x))=τ x+t)
    (ρ : ℝ) (_ρ₀ : 0<ρ) (ρr : ρ≤r) :
    let T := actualS1ShortLocalFlowSetoid U φ r A
    let p : U→Quotient T := Quotient.mk T
    ∀ (K : Set (Quotient T)) (_Kc : IsCompact K) (Γ : K→U) (_Γp : ∀ y,p (Γ y)=y.val),
      let J := Icc (-ρ) ρ
      Continuous (fun s : J×K=>φ (s.1.val,(Γ s.2).val)) →
      (∀ (s : J) (y : K),φ (s.val,(Γ y).val)∈U) →
      ∃ B : J×K→U,IsClosedEmbedding B ∧ IsCompact (range B) ∧
        (∀ z,(B z).val=φ (z.1.val,(Γ z.2).val))∧
        (∀ z,p (B z)=z.2.val∧τ (B z).val=τ (Γ z.2).val+z.1.val)∧
        ∀ z : U,z∈range B↔∃ y : K,p z=y.val∧τ z.val-τ (Γ y).val∈J := by
  intro T p K Kc Γ Γp J BC stay
  let B (z : J×K) : U := ⟨φ (z.1.val,(Γ z.2).val),stay z.1 z.2⟩
  have sR (z : J) : z.val∈Icc (-r) r :=
    ⟨by linarith only [ρr,z.property.1],z.property.2.trans ρr⟩
  have same (z : J×K) : p (B z)=z.2.val∧τ (B z).val=τ (Γ z.2).val+z.1.val := by
    have p' : p (Γ z.2)=p (B z) :=
      Quotient.sound (show T.r (Γ z.2) (B z) from ⟨z.1.val,sR z.1,rfl⟩)
    exact ⟨p'.symm.trans (Γp z.2),clk _ (Γ z.2).property _ (sR z.1)⟩
  have inj : Injective B := by
    intro z w E
    have base : z.2=w.2 :=
      Subtype.ext ((same z).1.symm.trans ((congrArg p E).trans (same w).1))
    have time : τ (B z).val=τ (B w).val := congrArg (fun x : U=>τ x.val) E
    rw [(same z).2,(same w).2,base] at time
    exact Prod.ext (Subtype.ext (add_left_cancel time)) base
  have bC : Continuous B := BC.subtype_mk _
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp Kc
  let _ : CompactSpace J := isCompact_iff_compactSpace.mp (isCompact_Icc : IsCompact (Icc (-ρ) ρ))
  refine ⟨B,bC.isClosedEmbedding inj,isCompact_range bC,fun _=>rfl,same,?_⟩
  intro z
  constructor
  · rintro ⟨w,rfl⟩
    refine ⟨w.2,(same w).1,?_⟩
    rw [(same w).2,add_sub_cancel_left]
    exact w.1.property
  · rintro ⟨y,Y,T'⟩
    let w : J×K := (⟨τ z.val-τ (Γ y).val,T'⟩,y)
    have wp : p (B w)=p z := (same w).1.trans Y.symm
    have wt : τ (B w).val=τ z.val := by
      rw [(same w).2]
      change τ (Γ y).val+(τ z.val-τ (Γ y).val)=τ z.val
      ring
    exact ⟨w,actualS1_true_short_class_and_clock_separate_the_labelled_source U φ r A τ clk
      (Prod.ext wp wt)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_the_same_true_compact_short_section_defines_the_exact_closed_clock_band_in_its_own_labelled_source
