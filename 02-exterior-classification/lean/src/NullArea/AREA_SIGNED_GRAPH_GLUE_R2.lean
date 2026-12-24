import NULL_AREA_LOCAL_SIGNED_GLUE_ALL_R2
import NULL_AREA_ACTUAL_BRANCH_AE_FLUX

open Set Filter Function MeasureTheory
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- The physical graph and the inverse branches agree on the true
Borel graph images, not necessarily in any neighborhood of them.
Assemble the signed integral from a pointwise calculation on the
smooth inverse branches and the genuine a.e. graph slope rule. -/
theorem nullArea_signedGraph_glue (F : SpaceModel → SpaceModel)
    (q b ρ w : SpaceModel → ℝ) (V : SpaceModel → ℝ × SpaceModel)
    {R C T : Set SpaceModel} (hR : MeasurableSet R) (hC : MeasurableSet C)
    (hInj : InjOn F R) (hdisj : Disjoint R C)
    (hReg : ∀ x ∈ R, ContDiffAt ℝ (1+1) F x ∧ ContDiffAt ℝ (1+1) q x ∧
      (fderiv ℝ F x).det ≠ 0)
    (hCut : volume (F '' T) = 0) (hCrit : volume (F '' C) = 0)
    (hV : IntegrableOn (nullAreaGraphFluxDensity b ρ V) (F '' R ∪ F '' T ∪ F '' C))
    (hW0 : ∀ x ∈ C, w x = 0)
    (hb : ∀ᵐ x : SpaceModel, DifferentiableAt ℝ b x)
    (hB : ∀ x ∈ R, b (F x) = q x)
    (hpoint : ∀ (e : OpenPartialHomeomorph SpaceModel SpaceModel)
      (x : SpaceModel), (e : SpaceModel → SpaceModel) = F → x ∈ R → x ∈ e.source →
      |(fderiv ℝ F x).det| * nullAreaGraphFluxDensity (q ∘ e.symm) ρ V (F x) = w x) :
    IntegrableOn w (R ∪ C) ∧
      (∫ x in R ∪ C, w x) =
        ∫ x in F '' R ∪ F '' T ∪ F '' C, nullAreaGraphFluxDensity b ρ V x := by
  apply nullArea_local_signed_glue_all F q hR hInj hC hdisj hReg hCut hCrit _ w hV hW0
  intro e A he hA hAR hAS hD
  have hI : MeasurableSet (F '' A) := by
    rw [← he]
    exact nullArea_regular_image_borel e hA hAS
  have hEq : EqOn b (q ∘ e.symm) (F '' A) := by
    rintro _ ⟨x,hx,rfl⟩
    have hw := hB x (hAR hx)
    rw [Function.comp_apply,← he,e.left_inv (hAS hx)]
    rw [congrFun he x]
    exact hw
  exact nullArea_graphFlux_branch_signed hA hI (hInj.mono hAR)
    (fun x hx => ((hReg x (hAR hx)).1).differentiableAt (by decide))
    (fun x hx => (hReg x (hAR hx)).2.2) hEq hb hD
    (fun x hx => hpoint e x he (hAR hx) (hAS hx))

end
end EMClassification
#print axioms EMClassification.nullArea_signedGraph_glue
