import TOD6_OTHER_END_ACTUAL_TRUE_PATH_PREFIX_R2
open Set Filter Function Topology
namespace EMClassification
noncomputable section
variable {X Y : Type*} [TopologicalSpace X]

/-- Keeping strict pressure on a closed prefix promotes it to the genuine
restricted label space; the real trajectory and its projection are unchanged. -/
theorem other_end_actual_prefix_restricts_to_strict_label
    (π : X → Y) (P : ℝ → Y) (K : Set X)
    (x : K) (a b : ℝ) (hab : a ≤ b)
    (A : OtherEndActualPathPrefix π P x.val a b)
    (hA : MapsTo A.lift (Icc a b) K) :
    ∃ B : OtherEndActualPathPrefix (fun z : K => π z.val) P x a b,
      ∀ t ∈ Icc a b, (B.lift t).val = A.lift t := by
  classical
  let B : ℝ → K := fun t => if ht : t ∈ Icc a b then ⟨A.lift t,hA ht⟩ else x
  have hVal (t : ℝ) (ht : t ∈ Icc a b) : (B t).val = A.lift t := by
    unfold B
    rw [dite_eq_left ht]
  have hC : ContinuousOn B (Icc a b) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hBase := continuousOn_iff_continuous_domRestrict.mp A.cont
    let f : Icc a b → K := fun t => ⟨A.lift t,hA t.property⟩
    have hf : Continuous f := hBase.subtype_mk (fun t => hA t.property)
    have hEq : (Icc a b).domRestrict B = f := by
      funext t
      exact Subtype.ext (hVal t t.property)
    rw [hEq]
    exact hf
  have hInit : B a = x := Subtype.ext ((hVal a ⟨le_rfl,hab⟩).trans A.initial)
  exact ⟨⟨B,hInit,hC,fun t ht => (congrArg π (hVal t ht)).trans (A.read t ht)⟩,hVal⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_prefix_restricts_to_strict_label
