import NULL_AREA_GRAPH_BRANCH_PARTIAL_AE
import NULL_AREA_REGULAR_PULLBACK_AE_R3
import NULL_AREA_REGULAR_PIECE_SIGNED_R2

open Set Filter Function MeasureTheory
open scoped BigOperators
namespace EMClassification
noncomputable section

/-- Coordinates of the actual evaluated graph flux, with the vertical
component and the three horizontal test-field components separated. -/
def nullAreaGraphFluxDensity (b ρ : SpaceModel → ℝ) (V : SpaceModel → ℝ × SpaceModel)
    (x : SpaceModel) : ℝ :=
  ρ x * ((V x).1 - ∑ i : Fin 3, fderiv ℝ b x (nullAreaWrittenAxis i) * (V x).2 i)

theorem nullArea_graphFlux_branch_signed {A : Set SpaceModel} {F : SpaceModel → SpaceModel}
    (hA : MeasurableSet A) (hI : MeasurableSet (F '' A)) (hin : InjOn F A)
    (hF : ∀ x ∈ A, DifferentiableAt ℝ F x)
    (hReg : ∀ x ∈ A, (fderiv ℝ F x).det ≠ 0)
    {b q ρ w : SpaceModel → ℝ} {V : SpaceModel → ℝ × SpaceModel}
    (he : EqOn b q (F '' A))
    (hb : ∀ᵐ y : SpaceModel, DifferentiableAt ℝ b y)
    (hq : ∀ y ∈ F '' A, DifferentiableAt ℝ q y)
    (hpoint : ∀ x ∈ A, |(fderiv ℝ F x).det| * nullAreaGraphFluxDensity q ρ V (F x) = w x) :
    ∀ᵐ x ∂volume.restrict A, |(fderiv ℝ F x).det| * nullAreaGraphFluxDensity b ρ V (F x) = w x := by
  have hd (i : Fin 3) :
      ∀ᵐ y ∂volume.restrict (F '' A),
        fderiv ℝ b y (nullAreaWrittenAxis i) = fderiv ℝ q y (nullAreaWrittenAxis i) :=
    nullArea_graph_branch_partial_ae hI he hb hq i
  have hda (i : Fin 3) :
      ∀ᵐ x ∂volume.restrict A,
        fderiv ℝ b (F x) (nullAreaWrittenAxis i) = fderiv ℝ q (F x) (nullAreaWrittenAxis i) :=
    nullArea_regular_pullback_ae hA hI hin hF hReg
      (measurableSet_eq_fun (measurable_fderiv_apply_const ℝ b (nullAreaWrittenAxis i))
        (measurable_fderiv_apply_const ℝ q (nullAreaWrittenAxis i))) (hd i)
  have ha : ∀ᵐ x ∂volume.restrict A, ∀ i : Fin 3,
      fderiv ℝ b (F x) (nullAreaWrittenAxis i) = fderiv ℝ q (F x) (nullAreaWrittenAxis i) :=
    ae_all_iff.mpr hda
  filter_upwards [ae_restrict_mem hA,ha] with x hx hd'
  simpa only [nullAreaGraphFluxDensity,hd'] using hpoint x hx

end
end EMClassification
#print axioms EMClassification.nullArea_graphFlux_branch_signed
