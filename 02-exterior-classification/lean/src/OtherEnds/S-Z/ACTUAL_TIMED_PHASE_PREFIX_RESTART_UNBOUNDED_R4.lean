import TOD6_OTHER_END_ACTUAL_TIMED_PHASE_PREFIX_GLUE_R3
open Set Filter Function Topology
namespace EMClassification
noncomputable section
variable {X : Type*} [TopologicalSpace X]

/-- An oriented corner does not stop at any finite time if the glued
physical phase closes and its unit arclength germ restarts. This version
preserves the full phase state and does not choose a new trajectory. -/
theorem other_end_actual_same_timed_phase_prefixes_reach_arbitrary_times
    (J : ℝ → (ℝ → X) → Prop) (x : X)
    (hUnique : ∀ c d, 0 ≤ c → c ≤ d →
      ∀ A : OtherEndTimedPhasePrefix J x c, ∀ B : OtherEndTimedPhasePrefix J x d,
        EqOn A.state B.state (Icc 0 c))
    (hFirst : ∃ t > 0, Nonempty (OtherEndTimedPhasePrefix J x t))
    (hRestart : ∀ b > 0, ∀ F : ℝ → X, F 0 = x → ContinuousOn F (Ico 0 b) →
      (∀ c > 0, ∀ A : OtherEndTimedPhasePrefix J x c, EqOn F A.state (Icc 0 c ∩ Ico 0 b)) →
      ∃ c > b, Nonempty (OtherEndTimedPhasePrefix J x c)) :
    ∀ T : ℝ, ∃ t > T, Nonempty (OtherEndTimedPhasePrefix J x t) := by
  let D : Set ℝ := {b | 0 < b ∧ Nonempty (OtherEndTimedPhasePrefix J x b)}
  obtain ⟨t,ht,hA⟩ := hFirst
  have htD : t ∈ D := ⟨ht,hA⟩
  have hN : D.Nonempty := ⟨t,htD⟩
  have hUnb : ¬ BddAbove D := by
    intro hB
    have hPos : 0 < sSup D := ht.trans_le (le_csSup hB htD)
    obtain ⟨F,hF₀,hF,hSame⟩ := other_end_actual_same_timed_prefixes_glue_below_stop
      J x hUnique D hN (fun _ hb => hb.2) hPos
    obtain ⟨c,hc,hC⟩ := hRestart (sSup D) hPos F hF₀ hF (fun s _ A => hSame s A)
    exact hc.not_ge (le_csSup hB (show c ∈ D from ⟨hPos.trans hc,hC⟩))
  intro T
  by_contra! h
  exact hUnb ⟨T,fun c hc => le_of_not_gt (fun hc' => (h c hc').false hc.2.some)⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_same_timed_phase_prefixes_reach_arbitrary_times
