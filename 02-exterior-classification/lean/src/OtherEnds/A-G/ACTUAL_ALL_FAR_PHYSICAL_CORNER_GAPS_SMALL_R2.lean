import TOD6_OTHER_END_ACTUAL_FIXED_GAP_UNIFORM_ALL_LABELS
import TOD6_OTHER_END_ACTUAL_PHYSICAL_UNIT_DIRECTIONS_EUCLIDEAN_NORM_LIMIT
import TOD6_OTHER_END_ACTUAL_PHYSICAL_GAP_UNIFORM_CARTESIAN
open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Uniform coalescence on all actual far-corner labels, after the same four
native eigenline prices and the original Killing contractions have been
produced. The norm in the conclusion is the genuine pulled-back cut metric. -/
theorem ClassificationInput.other_end_actual_all_far_physical_corner_gaps_are_small
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (x₀ : H.outside) (hx₀ : x₀ ∈ H.cutInExterior) (r : ℝ)
    (hDis : Disjoint (endTail E.ι E.R₀) (endTail H.selectedEnd.ι r))
    (hCof : ∀ t : ℝ, ∃ u : SpaceModel, t < ‖u‖ ∧ E.R₀ < ‖u‖ ∧
      ∃ p ∈ H.cutComponent x₀, p.val = E.ι u)
    {L : Type*} (x v w : L → SpaceModel) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hV : ∀ l, H.g (E.ι (x l)) (mfderiv CutModel STModel E.ι (x l) (v l))
      (mfderiv CutModel STModel E.ι (x l) (v l)) = 1)
    (hW : ∀ l, H.g (E.ι (x l)) (mfderiv CutModel STModel E.ι (x l) (w l))
      (mfderiv CutModel STModel E.ι (x l) (w l)) = 1)
    (hPhase : ∀ q : ℕ → L, Tendsto (fun n => ‖x (q n)‖) atTop atTop →
      ∃ α β γ δ : ℕ → ℝ,
        Tendsto α atTop (𝓝 0) ∧ Tendsto β atTop (𝓝 0) ∧
        Tendsto γ atTop (𝓝 0) ∧ Tendsto δ atTop (𝓝 0) ∧
        (H.arbitraryOriginalKIDEnd E).otherEndNativeTrueCornerPhase (x ∘ q) (v ∘ q) (w ∘ q) s α β γ δ) :
    ∀ ε > 0, ∃ R : ℝ, ∀ l : L, R < ‖x l‖ →
      H.g (E.ι (x l)) (mfderiv CutModel STModel E.ι (x l) (v l-w l))
        (mfderiv CutModel STModel E.ι (x l) (v l-w l)) < ε^2 := by
  classical
  intro ε hε
  obtain ⟨R₀,hR₀,hFloor⟩ := H.other_end_arbitrary_metricFloor E
  obtain ⟨η,hη,hMetric⟩ := H.other_end_actual_physical_gap_yields_uniform_cartesian_gap E ε hε
  by_contra! h
  have hChoose (n : ℕ) : ∃ l, (n:ℝ)+max R₀ E.R₀ < ‖x l‖ ∧
      ε^2 ≤ H.g (E.ι (x l)) (mfderiv CutModel STModel E.ι (x l) (v l-w l))
        (mfderiv CutModel STModel E.ι (x l) (v l-w l)) := h _
  choose q hX hGap using hChoose
  have hRad : Tendsto (fun n => ‖x (q n)‖) atTop atTop := by
    have hB : 0 ≤ max R₀ E.R₀ := E.R₀_pos.le.trans (le_max_right _ _)
    exact tendsto_atTop_mono (fun n => (le_add_of_nonneg_right hB).trans (hX n).le)
      tendsto_natCast_atTop_atTop
  have hFar₀ (n : ℕ) : R₀ < ‖x (q n)‖ :=
    (le_max_left R₀ E.R₀).trans_lt ((le_add_of_nonneg_left (Nat.cast_nonneg n)).trans_lt (hX n))
  have hFar (n : ℕ) : E.R₀ < ‖x (q n)‖ :=
    (le_max_right R₀ E.R₀).trans_lt ((le_add_of_nonneg_left (Nat.cast_nonneg n)).trans_lt (hX n))
  have hSz (u : L → SpaceModel)
      (hu : ∀ n, H.g (E.ι (x (q n))) (mfderiv CutModel STModel E.ι (x (q n)) (u (q n)))
        (mfderiv CutModel STModel E.ι (x (q n)) (u (q n))) = 1) (n : ℕ) : ‖u (q n)‖ ≤ 2 := by
    have hP := hFloor (x (q n)) (hFar₀ n) (u (q n))
    rw [hu n] at hP
    by_contra! h
    nlinarith only [hP,mul_pos (sub_pos.mpr h) (show 0 < ‖u (q n)‖+2 by positivity)]
  have hVL := H.other_end_actual_physical_unit_directions_have_euclidean_unit_limit E (x ∘ q) (v ∘ q)
    hRad (Filter.Eventually.of_forall (fun n => hV (q n)))
  have hWL := H.other_end_actual_physical_unit_directions_have_euclidean_unit_limit E (x ∘ q) (w ∘ q)
    hRad (Filter.Eventually.of_forall (fun n => hW (q n)))
  obtain ⟨α,β,γ,δ,hα,hβ,hγ,hδ,hP⟩ := hPhase q hRad
  exact H.other_end_actual_excludes_fixed_gap_escaping_native_corner_phase E x₀ hx₀ r hDis hCof
    (x ∘ q) (v ∘ q) (w ∘ q) hRad 2 η hη
    (hSz v (fun n => hV (q n))) (hSz w (fun n => hW (q n))) hVL hWL
    (fun n => hMetric (x (q n)) (hFar n) (v (q n)) (w (q n)) (hGap n)) s hs α β γ δ hα hβ hγ hδ hP

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_all_far_physical_corner_gaps_are_small
