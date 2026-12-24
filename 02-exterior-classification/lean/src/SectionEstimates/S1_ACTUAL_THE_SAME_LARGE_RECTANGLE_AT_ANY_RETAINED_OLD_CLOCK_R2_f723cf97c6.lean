import TOD4_TOD5_S1_ACTUAL_THE_FOUR_GENUINE_VISIBLE_FORMS_PAY_ONE_SMALL_BUFFERED_EXACT_TEMPORAL_RECTANGLE_R3

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology ContDiff
noncomputable section

set_option maxHeartbeats 1800000 in
/-- Recenter an actual large exact rectangle at the clock of any old
retained label in that rectangle. A face with strict height separation
is inactive in a small working rectangle; an equal face keeps exactly
its own physical defining graph. This allows choosing the final small
products after the short source has already been fixed. -/
theorem actualS1_true_large_exact_rectangle_recenters_at_any_closed_gap_clock_and_can_then_be_shrunk_inside_any_actual_buffer
    (D : Set (SpaceModel×ℝ)) (p : SpaceModel) (a : ℝ) (lo hi : SpaceModel → ℝ)
    (anchor : a ∈ Icc (lo p) (hi p))
    (L : ∀ᶠ y in 𝓝 p,ContDiffAt ℝ ∞ lo y)
    (H : ∀ᶠ y in 𝓝 p,ContDiffAt ℝ ∞ hi y)
    (simple : lo p=hi p → fderiv ℝ (hi-lo) p≠0)
    (R : ∀ᶠ q in 𝓝 (p,a),q∈D ↔ lo q.1<q.2 ∧ q.2<hi q.1) :
    ActualS1ExactVisibleNativeProductForm D p a ∧
      ∀ U : Set (SpaceModel×ℝ),U∈𝓝 (p,a) →
        Nonempty (ActualS1ExactVisibleNativeRectangle D U p a) := by
  have C₁ : ContinuousAt (fun q : SpaceModel×ℝ => lo q.1) (p,a) :=
    L.self_of_nhds.continuousAt.comp continuous_fst.continuousAt
  have C₂ : ContinuousAt (fun q : SpaceModel×ℝ => hi q.1) (p,a) :=
    H.self_of_nhds.continuousAt.comp continuous_fst.continuousAt
  have loclo : lo p=a ∨ ∀ᶠ q : SpaceModel×ℝ in 𝓝 (p,a),lo q.1<q.2 := by
    rcases eq_or_lt_of_le anchor.1 with eq|lt
    · exact Or.inl eq
    · exact Or.inr (C₁.eventually_lt continuous_snd.continuousAt lt)
  have lochi : hi p=a ∨ ∀ᶠ q : SpaceModel×ℝ in 𝓝 (p,a),q.2<hi q.1 := by
    rcases eq_or_lt_of_le anchor.2 with eq|lt
    · exact Or.inl eq.symm
    · exact Or.inr (continuous_snd.continuousAt.eventually_lt C₂ lt)
  have shape : ActualS1ExactVisibleNativeProductForm D p a := by
    rcases loclo with E|T
    · rcases lochi with F|Q
      · have P : fderiv ℝ (hi-lo) p≠0 := simple (E.trans F.symm)
        have C := (H.self_of_nhds.sub L.self_of_nhds).continuousAt_fderiv (by simp)
        have N : ∀ᶠ y in 𝓝 p,fderiv ℝ (hi-lo) y≠0 :=
          C.tendsto ((isClosed_singleton (x := (0 : SpaceModel→L[ℝ]ℝ))).isOpen_compl.mem_nhds P)
        exact .corner lo hi E F L H N R
      · exact .past lo E L ((R.and Q).mono fun _ h => h.1.trans (and_iff_left h.2))
    · rcases lochi with F|Q
      · exact .future hi F H ((R.and T).mono fun _ h => h.1.trans (and_iff_right h.2))
      · exact .interior ((R.and (T.and Q)).mono fun _ h => h.1.mpr h.2)
  exact ⟨shape,shape.small_exact_native_rectangle⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_true_large_exact_rectangle_recenters_at_any_closed_gap_clock_and_can_then_be_shrunk_inside_any_actual_buffer
