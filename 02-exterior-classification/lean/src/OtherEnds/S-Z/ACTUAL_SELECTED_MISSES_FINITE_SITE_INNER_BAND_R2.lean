import TOD6_OTHER_END_ACTUAL_ARBITRARY_MARKING_NO_FINITE_ESCAPE_R2
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Comparison of two genuine markings over the same old cut. If
a selected remote point lies in the inner finite radial band of a
comparison marking, its uniformly short physical radial path to
the fixed sphere cannot leave the selected remote tail. Thus the
selected escape bounds rule out the inner band altogether. -/
theorem ClassificationInput.other_end_actual_selected_cannot_stay_in_finite_site_inner_band
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (b : ℝ) (hb : E.R₀ < b)
    (D : ℝ) (hD : 0 ≤ D)
    (hShort : ∀ y : SpaceModel, E.R₀ < ‖y‖ → ‖y‖ ≤ b →
      ∃ (z : SpaceModel) (γ : ℝ → S),
        ‖z‖ = b ∧ Continuous γ ∧ γ 0 = E.cutChart y ∧ γ 1 = E.cutChart z ∧
        (∀ s ∈ Ioo (0:ℝ) 1, MDifferentiableAt RModel CutModel γ s) ∧
        ∀ s ∈ Ioo (0:ℝ) 1, H.g ((H.cut.inclusion ∘ γ) s)
          (velocity (H.cut.inclusion ∘ γ) s) (velocity (H.cut.inclusion ∘ γ) s) ≤ D^2/2)
    (hAway : ∃ r > H.R, Disjoint (H.selectedEnd.ι '' {x : SpaceModel | r ≤ ‖x‖})
      (E.ι '' {y : SpaceModel | ‖y‖ = b})) :
    ∃ R > H.R, ∀ x : SpaceModel, R < ‖x‖ → ∀ y : SpaceModel, E.R₀ < ‖y‖ →
      E.ι y = H.selectedEnd.ι x → b < ‖y‖ := by
  obtain ⟨R₁,hR₁,hNo⟩ := H.other_end_actualAFTail_noEscape H.selectedEnd
  obtain ⟨r,hr,hDis⟩ := hAway
  let R₂ := max r R₁
  let R := R₂+D
  have hr₂ : r ≤ R₂ := le_max_left _ _
  have hRR : H.R < R := hr.trans_le (hr₂.trans (le_add_of_nonneg_right hD))
  refine ⟨R,hRR,?_⟩
  intro x hx y hy he
  by_contra! hle
  obtain ⟨z,γ,hz,hC,h0,h1,hDiff,hCost⟩ := hShort y hy hle
  have hEx : H.selectedEnd.R₀ < ‖x‖ :=
    H.beyond_original_radius.trans (hRR.trans hx)
  have hXY : E.cutChart y = H.selectedEnd.cutChart x :=
    H.cut.embedding.injective ((E.sameCut hy).symm.trans (he.trans (H.selectedEnd.sameCut hEx)))
  have hS : γ 0 ∈ H.selectedEnd.site := h0.symm ▸ hXY.symm ▸ (H.selectedEnd.chartTo hEx)
  have hY : ‖H.selectedEnd.cutChartInverse (γ 0)‖ = ‖x‖ := by
    rw [h0,hXY,H.selectedEnd.chartLeft hEx]
  obtain ⟨u,hu,hEq⟩ := hNo R₂ (le_max_right _ _) γ D hC hD hDiff hCost
    hS (hY.symm ▸ hx) (right_mem_Icc.mpr zero_le_one)
  have hU : H.selectedEnd.R₀ < ‖u‖ := hR₁.trans_le ((le_max_right _ _).trans hu)
  have hZu : E.ι z = H.selectedEnd.ι u := by
    have hz' : E.R₀ < ‖z‖ := by rw [hz]; exact hb
    rw [E.sameCut hz',H.selectedEnd.sameCut hU]
    exact congrArg H.cut.inclusion (h1.symm.trans hEq.symm)
  exact Set.disjoint_left.mp hDis ⟨u,hr₂.trans hu,hZu.symm⟩ ⟨z,hz,rfl⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_selected_cannot_stay_in_finite_site_inner_band

