import TOD6_OTHER_END_ACTUAL_ARBITRARY_MARKING_CLOSED_TAIL_R2
import TOD6_OTHER_END_ACTUAL_RETURN_SUM_COMPACT_MIN_R2
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Exact nonselected-cut plane set in the original DOC is closed.
The ordinary Cartesian plane is taken so far from the origin that
its truncation in the marked site never creates an inner face. -/
theorem ClassificationInput.other_end_actual_far_cartesian_planes_are_closed_in_same_cut_component
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (x₀ : H.outside) (hx₀ : x₀ ∈ H.cutInExterior)
    (L : SpaceModel →L[ℝ] ℝ) :
    ∃ R > E.R₀, ∀ c : ℝ, ‖L‖ * R < |c| →
      IsClosed {p : H.outside | p ∈ H.cutComponent x₀ ∧
        ∃ x : SpaceModel, E.R₀ < ‖x‖ ∧ E.ι x = p.val ∧ L x = c} := by
  obtain ⟨R,hR,hClosed⟩ := H.other_end_actual_arbitrary_marking_far_tails_are_closed E
  refine ⟨R,hR,?_⟩
  intro c hc
  let D : Set S := E.cutChart '' {x : SpaceModel | R ≤ ‖x‖}
  let f := L ∘ E.cutChartInverse
  let K := D ∩ f ⁻¹' {c}
  have hD : IsClosed D := hClosed R le_rfl
  have hDS : D ⊆ E.site := by rintro _ ⟨x,hx,rfl⟩; exact E.chartTo (hR.trans_le hx)
  have hf : ContinuousOn f D :=
    L.continuous.comp_continuousOn (E.chartInverseSmooth.continuousOn.mono hDS)
  have hK : IsClosed K := hf.preimage_isClosed_of_isClosed hD isClosed_singleton
  have hRel := (H.cutComponent_closed x₀ hx₀).inter (H.actualCutClosedImage_closedInOutside K hK)
  have hEq : H.cutComponent x₀ ∩ ((Subtype.val : H.outside → M) ⁻¹' (H.cut.inclusion '' K)) =
      {p : H.outside | p ∈ H.cutComponent x₀ ∧
        ∃ x : SpaceModel, E.R₀ < ‖x‖ ∧ E.ι x = p.val ∧ L x = c} := by
    ext p
    constructor
    · rintro ⟨hp,u,⟨⟨x,hx,rfl⟩,hC⟩,he⟩
      have hx' : E.R₀ < ‖x‖ := hR.trans_le hx
      have hLevel : L x = c := by
        change L (E.cutChartInverse (E.cutChart x)) = c at hC
        rwa [E.chartLeft hx'] at hC
      exact ⟨hp,x,hx',(E.sameCut hx').trans he,hLevel⟩
    · rintro ⟨hp,x,hx,he,hL⟩
      have hx' : R ≤ ‖x‖ := by
        by_contra! h
        have hNorm := L.le_opNorm x
        rw [hL,Real.norm_eq_abs] at hNorm
        have hCompare := mul_le_mul_of_nonneg_left h.le (norm_nonneg L)
        linarith
      refine ⟨hp,E.cutChart x,⟨⟨x,hx',rfl⟩,?_⟩,(E.sameCut hx).symm.trans he⟩
      change L (E.cutChartInverse (E.cutChart x)) = c
      simpa only [E.chartLeft hx] using hL
  exact hEq ▸ hRel

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_far_cartesian_planes_are_closed_in_same_cut_component



