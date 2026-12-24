import TOD4_S1_ACTUAL_WEAK_HEIGHT_CONTACT_LINE_LIPSCHITZ

open Set Filter Function Topology
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

private theorem local_contact_chord_mvt
    (f : ℝ→ℝ) (a b L : ℝ) (C : ContinuousOn f (Icc a b)) (ab : a≤b)
    (D : ∀ t∈Ioo a b,DifferentiableAt ℝ f t ∧ |deriv f t|≤L) :
    |f b-f a|≤L*(b-a) := by
  rcases eq_or_lt_of_le ab with h|h
  · subst b
    simp
  · obtain ⟨t,T,E⟩ := exists_deriv_eq_slope f h C (fun y Y=>(D y Y).1.differentiableWithinAt)
    have S := (D t T).2
    rw [E,abs_div,abs_of_pos (sub_pos.mpr h)] at S
    exact (div_le_iff₀ (sub_pos.mpr h)).mp S

/-- The true weak graph on a native visible chord only needs
relative continuity there. Infinitely many contacts do not cost
more than the first and last: both outer open pieces use the
same actual old-cut derivative, and the middle piece uses the
actual null-height price between the old contacts. -/
theorem actualS1_same_native_weak_contact_chord_keeps_its_Lipschitz_price_using_only_relative_continuity
    (f g : ℝ→ℝ) (a b L : ℝ) (ab : a≤b)
    (C : ContinuousOn f (Icc a b)) (G : ContinuousOn g (Icc a b))
    (smoothPart : ∀ t∈Ioo a b,f t≠g t→DifferentiableAt ℝ f t∧|deriv f t|≤L)
    (contact : ∀ x∈Icc a b,∀ y∈Icc a b,x≤y→|g y-g x|≤L*(y-x)) :
    |f b-f a|≤L*(b-a) := by
  let S := Icc a b
  let D : Set S := {t | f t.val=g t.val}
  let T := Subtype.val '' D
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp isCompact_Icc
  have Kc : IsCompact T := (isClosed_eq (continuousOn_iff_continuous_domRestrict.mp C)
    (continuousOn_iff_continuous_domRestrict.mp G) : IsClosed D).isCompact.image continuous_subtype_val
  have read (t : ℝ) : t∈T↔t∈S∧f t=g t := by
    constructor
    · rintro ⟨x,X,rfl⟩
      exact ⟨x.property,X⟩
    · rintro ⟨X,E⟩
      exact ⟨⟨t,X⟩,E,rfl⟩
  by_cases empty : T.Nonempty
  · obtain ⟨p,P,minP⟩ := Kc.exists_isMinOn empty continuous_id.continuousOn
    obtain ⟨q,Q,maxQ⟩ := Kc.exists_isMaxOn empty continuous_id.continuousOn
    have pq : p≤q := minP Q
    have sP := (read p).mp P
    have sQ := (read q).mp Q
    have Left (t : ℝ) (T' : t∈Ioo a p) : DifferentiableAt ℝ f t∧|deriv f t|≤L := by
      have tB : t∈Ioo a b := ⟨T'.1,T'.2.trans_le sP.1.2⟩
      apply smoothPart t tB
      intro E
      exact T'.2.not_ge (minP ((read t).mpr ⟨Ioo_subset_Icc_self tB,E⟩))
    have R (t : ℝ) (T' : t∈Ioo q b) : DifferentiableAt ℝ f t∧|deriv f t|≤L := by
      have tB : t∈Ioo a b := ⟨sQ.1.1.trans_lt T'.1,T'.2⟩
      apply smoothPart t tB
      intro E
      exact T'.1.not_ge (maxQ ((read t).mpr ⟨Ioo_subset_Icc_self tB,E⟩))
    have Al := local_contact_chord_mvt f a p L (C.mono (Icc_subset_Icc_right sP.1.2)) sP.1.1 Left
    have Ar := local_contact_chord_mvt f q b L (C.mono (Icc_subset_Icc_left sQ.1.1)) sQ.1.2 R
    have Am : |f q-f p|≤L*(q-p) := by
      rw [sQ.2,sP.2]
      exact contact p sP.1 q sQ.1 pq
    have A := (abs_add_le (f b-f q) ((f q-f p)+(f p-f a))).trans
      (add_le_add le_rfl (abs_add_le (f q-f p) (f p-f a)))
    rw [show (f b-f q)+((f q-f p)+(f p-f a))=f b-f a by ring] at A
    exact A.trans ((add_le_add Ar (add_le_add Am Al)).trans_eq (by ring))
  · apply local_contact_chord_mvt f a b L C ab
    intro t tB
    apply smoothPart t tB
    intro E
    exact empty ⟨t,(read t).mpr ⟨Ioo_subset_Icc_self tB,E⟩⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_native_weak_contact_chord_keeps_its_Lipschitz_price_using_only_relative_continuity
