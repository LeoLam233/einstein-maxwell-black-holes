import TOD6_OTHER_END_ACTUAL_GLUE_PREFIXES_BELOW_STOP_R3
import TOD6_OTHER_END_ACTUAL_PREFIX_JOINS_RIGHT_CONTINUATION_R2
open Set Filter Function Topology
namespace EMClassification
noncomputable section
variable {X Y : Type*} [TopologicalSpace X] [T2Space X]

/-- First stopping time for one radius of the actual projected disk. To
extend beyond the supremum one needs a limit IN the same label space,
not just convergence of its coordinates in an ambient chart. -/
theorem other_end_actual_no_stop_when_same_label_closes_and_continues
    (π : X → Y) (P : ℝ → Y) (x : X) (a b : ℝ)
    (hLocal : ∀ q : X, ∃ U ∈ 𝓝 q, InjOn π U)
    (hFirst : ∃ c ∈ Ioc a b, Nonempty (OtherEndActualPathPrefix π P x a c))
    (hClose : ∀ c ∈ Ioc a b, ∀ F : ℝ → X, F a = x →
      ContinuousOn F (Ico a c) → (∀ t ∈ Ico a c, π (F t) = P t) →
      Nonempty (OtherEndActualPathPrefix π P x a c))
    (hRight : ∀ c ∈ Ioo a b, ∀ A : OtherEndActualPathPrefix π P x a c,
      ∃ d ∈ Ioc c b, ∃ G : ℝ → X, G c = A.lift c ∧
        ContinuousOn G (Icc c d) ∧ ∀ t ∈ Icc c d, π (G t) = P t) :
    Nonempty (OtherEndActualPathPrefix π P x a b) := by
  let D : Set ℝ := {c ∈ Ioc a b | Nonempty (OtherEndActualPathPrefix π P x a c)}
  obtain ⟨c,hc,hPref⟩ := hFirst
  have hcD : c ∈ D := ⟨hc,hPref⟩
  have hD : D.Nonempty := ⟨c,hcD⟩
  have hbd : BddAbove D := ⟨b,fun _ ht => ht.1.2⟩
  have ha : a < sSup D := hc.1.trans_le (le_csSup hbd hcD)
  have hle : sSup D ≤ b := csSup_le hD (fun _ ht => ht.1.2)
  obtain ⟨F,hFa,hFc,hFR,_⟩ := other_end_actual_unique_prefixes_glue_below_supremum
    π P x a hLocal D hD (fun _ ht => ht.2) ha
  obtain ⟨A⟩ := hClose (sSup D) ⟨ha,hle⟩ F hFa hFc hFR
  have hs : sSup D = b := by
    by_contra hn
    obtain ⟨d,hd,G,hGc,hCont,hRead⟩ := hRight (sSup D) ⟨ha,lt_of_le_of_ne hle hn⟩ A
    obtain ⟨B,_,_⟩ := other_end_actual_prefix_composes_with_same_label_continuation
      π P x a (sSup D) d ha.le hd.1.le A G hGc hCont hRead
    have hdD : d ∈ D := ⟨⟨ha.trans hd.1,hd.2⟩,⟨B⟩⟩
    exact (not_lt_of_ge (le_csSup hbd hdD)) hd.1
  exact hs ▸ Nonempty.intro A

end
end EMClassification
#print axioms EMClassification.other_end_actual_no_stop_when_same_label_closes_and_continues

