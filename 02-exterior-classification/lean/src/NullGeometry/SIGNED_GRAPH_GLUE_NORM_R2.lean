import NULL_AREA_SIGNED_GRAPH_GLUE_R2

open Set Filter Function MeasureTheory
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- Absolute version of the same physical graph pullback. This
pays the countable label sum and Tonelli, not merely the signed
integral identity on each cell. -/
theorem nullArea_signedGraph_glue_norm (F : SpaceModel → SpaceModel)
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
    (∫ x in R ∪ C, |w x|) = ∫ x in F '' R, |nullAreaGraphFluxDensity b ρ V x| := by
  let v := fun x => |nullAreaGraphFluxDensity b ρ V x|
  let w' := fun x => |w x|
  have hI : IntegrableOn v (F '' R ∪ F '' T ∪ F '' C) := hV.abs
  refine (nullArea_local_signed_glue_all F q hR hInj hC hdisj hReg hCut hCrit v w' hI
    (fun x hx => by change |w x| = _; rw [hW0 x hx,abs_zero]) ?_).2.trans
      (nullArea_flux_drop_null_images volume F hCut hCrit v).2
  · intro e A he hA hAR hAS hD
    have hIm : MeasurableSet (F '' A) := by
      rw [← he]
      exact nullArea_regular_image_borel e hA hAS
    have hEq : EqOn b (q ∘ e.symm) (F '' A) := by
      rintro _ ⟨x,hx,rfl⟩
      have hw := hB x (hAR hx)
      rw [Function.comp_apply,← he,e.left_inv (hAS hx)]
      rw [congrFun he x]
      exact hw
    have hp := nullArea_graphFlux_branch_signed hA hIm (hInj.mono hAR)
      (fun x hx => ((hReg x (hAR hx)).1).differentiableAt (by decide))
      (fun x hx => (hReg x (hAR hx)).2.2) hEq hb hD
      (fun x hx => hpoint e x he (hAR hx) (hAS hx))
    filter_upwards [hp] with x hx
    change |(fderiv ℝ F x).det| * |nullAreaGraphFluxDensity b ρ V (F x)| = |w x|
    calc
      _ = abs (abs ((fderiv ℝ F x).det) * nullAreaGraphFluxDensity b ρ V (F x)) := by
        rw [abs_mul,abs_abs]
      _ = _ := congrArg abs hx

end
end EMClassification
#print axioms EMClassification.nullArea_signedGraph_glue_norm
