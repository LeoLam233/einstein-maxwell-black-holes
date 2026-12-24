import TOD6_OTHER_END_ACTUAL_NATIVE_CORNER_PHASE_SAME_SUBSEQUENCE
import TOD6_OTHER_END_ACTUAL_UNIFORM_GAP_TWO_DISTINCT_SUBSEQ_LIMITS
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- A uniformly separated escaping sequence of the two true normals
is impossible once the physical signed pairing producer has delivered
the native four small eigenvalues and original Killing tangencies. -/
theorem ClassificationInput.other_end_actual_excludes_fixed_gap_escaping_native_corner_phase
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (x₀ : H.outside) (hx₀ : x₀ ∈ H.cutInExterior) (r : ℝ)
    (hDis : Disjoint (endTail E.ι E.R₀) (endTail H.selectedEnd.ι r))
    (hCof : ∀ t : ℝ, ∃ u : SpaceModel, t < ‖u‖ ∧ E.R₀ < ‖u‖ ∧
      ∃ p ∈ H.cutComponent x₀, p.val = E.ι u)
    (x a b : ℕ → SpaceModel) (hX : Tendsto (fun n => ‖x n‖) atTop atTop)
    (C η : ℝ) (hη : 0 < η)
    (hA : ∀ n, ‖a n‖ ≤ C) (hB : ∀ n, ‖b n‖ ≤ C)
    (hAn : Tendsto (fun n => ‖a n‖) atTop (𝓝 1))
    (hBn : Tendsto (fun n => ‖b n‖) atTop (𝓝 1))
    (hGap : ∀ n, η ≤ dist (a n) (b n))
    (s : ℝ) (hs : s = 1 ∨ s = -1)
    (α β γ δ : ℕ → ℝ) (hα : Tendsto α atTop (𝓝 0)) (hβ : Tendsto β atTop (𝓝 0))
    (hγ : Tendsto γ atTop (𝓝 0)) (hδ : Tendsto δ atTop (𝓝 0))
    (hPhase : (H.arbitraryOriginalKIDEnd E).otherEndNativeTrueCornerPhase x a b s α β γ δ) :
    False := by
  obtain ⟨u,v,hu,hv,hne,σ,hσ,hU,hV⟩ :=
    other_end_actual_uniform_gap_produces_two_distinct_limiting_directions a b C η hη hA hB hAn hBn hGap
  have hσ' := hσ.tendsto_atTop
  have hP := (H.arbitraryOriginalKIDEnd E).other_end_actual_true_corner_phase_preserved_by_same_subsequence
    x a b s α β γ δ hPhase σ hσ'
  exact hne (H.other_end_actual_two_true_corner_normal_limits_coalesce_at_same_site E x₀ hx₀ r hDis hCof
    (x ∘ σ) (hX.comp hσ') (a ∘ σ) (b ∘ σ) u v hu hv hU hV s hs
    (α ∘ σ) (β ∘ σ) (γ ∘ σ) (δ ∘ σ)
    (hα.comp hσ') (hβ.comp hσ') (hγ.comp hσ') (hδ.comp hσ') hP)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_excludes_fixed_gap_escaping_native_corner_phase