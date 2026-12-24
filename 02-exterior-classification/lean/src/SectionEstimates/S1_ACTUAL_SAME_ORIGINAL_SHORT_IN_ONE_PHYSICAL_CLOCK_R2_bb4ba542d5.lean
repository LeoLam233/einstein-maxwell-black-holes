import TOD4_S1_ACTUAL_SHORT_VERTICAL_QUOTIENT_NO_GLOBAL_FLOW
import TOD4_S1_ACTUAL_VISIBLE_WEAK_HEIGHT_NATIVE_OVERLAP

open Set Filter Function Topology
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- Representatives of one actual short vertical class have
one common clock on their overlap. The normalized time
determines the representative change, and the true restart
triangle identifies every common height on the same original
separated source. This does not follow from merely equal
ambient projections. -/
theorem actualS1_one_true_short_class_reads_both_native_lines_by_the_same_temporal_clock
    {X : Type*} [TopologicalSpace X] (U : Set X) (φ : ℝ×X→X) (r : ℝ)
    (D : ActualS1ShortLocalFlowData U φ r) (τ : X→ℝ)
    (clock : ∀ x∈U,∀ t∈Icc (-r) r,τ (φ (t,x))=τ x+t)
    (f g : ℝ→U) (J K : Set ℝ) (a b : ℝ)
    (atF : τ (f a).val=a) (atG : τ (g b).val=b)
    (_fshort : ∀ t∈J,t-a∈Icc (-r) r) (gshort : ∀ t∈K,t-b∈Icc (-r) r)
    (F : ∀ t∈J,φ (t-a,(f a).val)=(f t).val)
    (G : ∀ t∈K,φ (t-b,(g b).val)=(g t).val) :
    let S := actualS1ShortLocalFlowSetoid U φ r D
    let p : U→Quotient S := Quotient.mk S
    p (f a)=p (g b)→∀ t∈J∩K,f t=g t := by
  intro S p same t T
  obtain ⟨s,S',E⟩ : ∃ s∈Icc (-r) r,φ (s,(f a).val)=(g b).val := Quotient.exact same
  have H := clock (f a).val (f a).property s S'
  rw [E,atF,atG] at H
  have R := D.compose (f a).val (f a).property (g b).val (g b).property (g t).val (g t).property
    s S' (t-b) (gshort t T.2) E (G t T.2)
  have R' : s+(t-b)=t-a := by linarith only [H]
  rw [R',F t T.1] at R
  exact Subtype.ext R

/-- Once the two actual visible windows read the same short
vertical class, their weak heights agree whenever both contacts
lie in the common closed visible time span. The original
retained past/future memberships, not the artificial window
tops or bottoms, determine that agreement. -/
theorem actualS1_original_weak_heights_agree_across_the_same_true_normalized_vertical_class
    {X M : Type*} [TopologicalSpace X] (U : Set X) (φ : ℝ×X→X) (r : ℝ)
    (D : ActualS1ShortLocalFlowData U φ r) (τ : X→ℝ)
    (clock : ∀ x∈U,∀ t∈Icc (-r) r,τ (φ (t,x))=τ x+t)
    (π : X→M) (P F : Set M) (PF : Disjoint P F)
    (f g : ℝ→U) (l₁ r₁ l₂ r₂ s₁ s₂ a b : ℝ)
    (atF : τ (f a).val=a) (atG : τ (g b).val=b)
    (fshort : ∀ t∈Ioo l₁ r₁,t-a∈Icc (-r) r)
    (gshort : ∀ t∈Ioo l₂ r₂,t-b∈Icc (-r) r)
    (fmove : ∀ t∈Ioo l₁ r₁,φ (t-a,(f a).val)=(f t).val)
    (gmove : ∀ t∈Ioo l₂ r₂,φ (t-b,(g b).val)=(g t).val)
    (H₁ : s₁∈Icc l₁ r₁∩Icc l₂ r₂) (H₂ : s₂∈Icc l₁ r₁∩Icc l₂ r₂)
    (L₁ : ∀ t∈Ioo l₁ r₁,t<s₁→π (f t).val∈P)
    (R₁ : ∀ t∈Ioo l₁ r₁,s₁<t→π (f t).val∈F)
    (L₂ : ∀ t∈Ioo l₂ r₂,t<s₂→π (g t).val∈P)
    (R₂ : ∀ t∈Ioo l₂ r₂,s₂<t→π (g t).val∈F) :
    let S := actualS1ShortLocalFlowSetoid U φ r D
    let p : U→Quotient S := Quotient.mk S
    p (f a)=p (g b)→s₁=s₂ := by
  intro S p same
  have E := actualS1_one_true_short_class_reads_both_native_lines_by_the_same_temporal_clock
    U φ r D τ clock f g (Ioo l₁ r₁) (Ioo l₂ r₂) a b atF atG fshort gshort fmove gmove same
  exact actualS1_true_visible_weak_height_agrees_across_native_clock_overlap P F PF
    (fun t=>π (f t).val) (fun t=>π (g t).val) l₁ r₁ l₂ r₂ s₁ s₂ H₁ H₂
    (fun t T=>congrArg (π∘Subtype.val) (E t T)) L₁ R₁ L₂ R₂

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_one_true_short_class_reads_both_native_lines_by_the_same_temporal_clock
#print axioms EMClassification.Tod4.actualS1_original_weak_heights_agree_across_the_same_true_normalized_vertical_class



