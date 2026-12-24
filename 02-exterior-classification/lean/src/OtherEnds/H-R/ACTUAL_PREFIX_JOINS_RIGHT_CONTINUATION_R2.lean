import TOD6_OTHER_END_ACTUAL_TRUE_PATH_PREFIX_R2
open Set Filter Function Topology
namespace EMClassification
noncomputable section
variable {X Y : Type*} [TopologicalSpace X]

theorem other_end_actual_prefix_composes_with_same_label_continuation
    (π : X → Y) (P : ℝ → Y) (x : X) (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c)
    (A : OtherEndActualPathPrefix π P x a b) (F : ℝ → X)
    (hJoin : F b = A.lift b) (hF : ContinuousOn F (Icc b c))
    (hRead : ∀ t ∈ Icc b c, π (F t) = P t) :
    ∃ B : OtherEndActualPathPrefix π P x a c,
      EqOn B.lift A.lift (Icc a b) ∧ EqOn B.lift F (Icc b c) := by
  let G : ℝ → X := fun s => if s ≤ b then A.lift s else F s
  have hA : EqOn G A.lift (Icc a b) := fun _ ht => ite_eq_left ht.2
  have hB : EqOn G F (Icc b c) := by
    intro t ht
    by_cases hb : t ≤ b
    · have he := le_antisymm hb ht.1
      subst t
      exact (ite_eq_left le_rfl).trans hJoin.symm
    · exact ite_eq_right hb
  have hEq : Icc a b ∪ Icc b c = Icc a c := by
    ext s
    constructor
    · rintro (h|h)
      · exact ⟨h.1,h.2.trans hbc⟩
      · exact ⟨hab.trans h.1,h.2⟩
    · intro h
      rcases le_total s b with hs|hs
      · exact Or.inl ⟨h.1,hs⟩
      · exact Or.inr ⟨hs,h.2⟩
  have hC : ContinuousOn G (Icc a c) := by
    rw [←hEq]
    exact (A.cont.congr hA).union_of_isClosed (hF.congr hB) isClosed_Icc isClosed_Icc
  have hFull : ∀ t ∈ Icc a c, π (G t) = P t := by
    rw [←hEq]
    intro t ht
    rcases ht with ht|ht
    · rw [hA ht]
      exact A.read t ht
    · rw [hB ht]
      exact hRead t ht
  let B : OtherEndActualPathPrefix π P x a c :=
    ⟨G,(hA ⟨le_rfl,hab⟩).trans A.initial,hC,hFull⟩
  exact ⟨B,hA,hB⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_prefix_composes_with_same_label_continuation
