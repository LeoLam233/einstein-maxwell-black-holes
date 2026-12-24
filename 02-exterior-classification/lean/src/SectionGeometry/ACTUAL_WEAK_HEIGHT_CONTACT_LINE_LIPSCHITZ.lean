import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-! A visible height's restriction to a real chart line has the
same Lipschitz price on its smooth original-cut pieces and on
its actual endpoint contact pieces. Only the first and last
contact are needed, even with infinitely many switches. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology
noncomputable section

private theorem actualS1_contact_free_segment_slope_price
    (f : ℝ→ℝ) (a b L : ℝ) (C : Continuous f) (H : a≤b)
    (D : ∀ t∈Ioo a b,DifferentiableAt ℝ f t ∧ |deriv f t|≤L) :
    |f b-f a|≤L*(b-a) := by
  rcases eq_or_lt_of_le H with h|h
  · subst b
    simp
  · obtain ⟨t,T,E⟩ := exists_deriv_eq_slope f h C.continuousOn
      (fun y Y=>(D y Y).1.differentiableWithinAt)
    have P := (D t T).2
    rw [E,abs_div,abs_of_pos (sub_pos.mpr h)] at P
    exact (div_le_iff₀ (sub_pos.mpr h)).mp P

theorem actualS1_same_height_on_weak_contact_and_original_cut_line_is_Lipschitz
    (f g : ℝ→ℝ) (a b L : ℝ) (H : a≤b) (C : Continuous f) (G : Continuous g)
    (smoothPart : ∀ t∈Ioo a b,f t≠g t→DifferentiableAt ℝ f t ∧ |deriv f t|≤L)
    (contact : ∀ x∈Icc a b,∀ y∈Icc a b,x≤y→|g y-g x|≤L*(y-x)) :
    |f b-f a|≤L*(b-a) := by
  let K := Icc a b ∩ {t : ℝ | f t=g t}
  have CK : IsCompact K := isCompact_Icc.inter_right (isClosed_eq C G)
  by_cases E : K.Nonempty
  · obtain ⟨p,P,minp⟩ := CK.exists_isMinOn E continuous_id.continuousOn
    obtain ⟨q,Q,maxq⟩ := CK.exists_isMaxOn E continuous_id.continuousOn
    have pq : p≤q := minp Q
    have left (t : ℝ) (T : t∈Ioo a p) : DifferentiableAt ℝ f t ∧ |deriv f t|≤L := by
      have U : t∈Ioo a b := ⟨T.1,T.2.trans_le P.1.2⟩
      apply smoothPart t U
      intro E'
      exact T.2.not_ge (minp ⟨⟨U.1.le,U.2.le⟩,E'⟩)
    have right (t : ℝ) (T : t∈Ioo q b) : DifferentiableAt ℝ f t ∧ |deriv f t|≤L := by
      have U : t∈Ioo a b := ⟨Q.1.1.trans_lt T.1,T.2⟩
      apply smoothPart t U
      intro E'
      exact T.1.not_ge (maxq ⟨⟨U.1.le,U.2.le⟩,E'⟩)
    have A := actualS1_contact_free_segment_slope_price f a p L C P.1.1 left
    have B := actualS1_contact_free_segment_slope_price f q b L C Q.1.2 right
    have M : |f q-f p|≤L*(q-p) := by
      rw [show f p=g p from P.2,show f q=g q from Q.2]
      exact contact p P.1 q Q.1 pq
    have T := (abs_add_le (f b-f q) ((f q-f p)+(f p-f a))).trans
      (add_le_add le_rfl (abs_add_le (f q-f p) (f p-f a)))
    have Eq : (f b-f q)+((f q-f p)+(f p-f a))=f b-f a := by ring
    rw [Eq] at T
    exact T.trans ((add_le_add B (add_le_add M A)).trans_eq (by ring))
  · apply actualS1_contact_free_segment_slope_price f a b L C H
    intro t T
    apply smoothPart t T
    intro E'
    exact E ⟨t,⟨⟨T.1.le,T.2.le⟩,E'⟩⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualS1_same_height_on_weak_contact_and_original_cut_line_is_Lipschitz
