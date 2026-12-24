import TOD6_OTHER_END_ACTUAL_SPACELIKE_TRANSLATION_BOUNDS_SAME_SITE_R7
import TOD2_ANY_END_KID_ACTUAL_DOC_TRANSLATION_FROM_ZERO_SKEW_R6
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput

/-- A cofinal component of the visible original cut with zero common
skew has a nonzero nonspacelike asymptotic translation. This theorem
does not yet rule out the null branch or orient the translation. -/
theorem other_end_actual_zero_skew_cofinal_original_component_has_causal_limit
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (x₀ : H.outside) (hx₀ : x₀ ∈ H.cutInExterior) (s : ℝ)
    (hDis : Disjoint (endTail E.ι E.R₀) (endTail H.selectedEnd.ι s))
    (hCof : ∀ r : ℝ, ∃ u : SpaceModel, r < ‖u‖ ∧ E.R₀ < ‖u‖ ∧
      ∃ p ∈ H.cutComponent x₀, p.val = E.ι u)
    (hZero : ∀ v : SpaceModel, ‖v‖ = 1 →
      Tendsto (fun r : ℝ => (H.arbitraryOriginalKIDEnd E).normOriginalKIDSkewVec (r • v)) atTop (𝓝 0)) :
    ∃ R : ℝ, ∃ C > 0, ∃ Tlim : Ix4 → ℝ, Tlim ≠ 0 ∧
      ‖(WithLp.toLp 2 (fun i : Ix3 => Tlim i.succ) : SpaceModel)‖ ≤ |(-Tlim 0)| ∧
      ∀ u : SpaceModel, R ≤ ‖u‖ → ‖(H.arbitraryOriginalKIDEnd E).normOriginalKIDValueVec u - Tlim‖
        ≤ C * ‖u‖^(-E.exponent) := by
  let Q := H.arbitraryOriginalKIDEnd E
  have hd (r : ℝ) : ∃ u : SpaceModel, r < ‖u‖ ∧ Q.selectedEnd.ι u ∈ Q.raw.outside := by
    obtain ⟨u,hu,_,p,_,he⟩ := hCof r
    exact ⟨u,hu,he ▸ p.property⟩
  obtain ⟨R,_,C,hC,Tlim,hT,_,hR⟩ := Q.original_arbitrary_DOC_end_translation_from_same_zero_skew hd hZero
  have hRate (u : SpaceModel) (hu : R ≤ ‖u‖) := (hR u hu).1
  refine ⟨R,C,hC,Tlim,hT,?_ ,hRate⟩
  by_contra! hSp
  obtain ⟨B,hB⟩ := H.other_end_actual_spacelike_translation_bounds_same_original_site
    E x₀ hx₀ s hDis Tlim R C hC hRate hSp
  obtain ⟨u,hu,hU,hp⟩ := hCof B
  exact (not_lt_of_ge (hB u hU hp)) hu

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_zero_skew_cofinal_original_component_has_causal_limit
