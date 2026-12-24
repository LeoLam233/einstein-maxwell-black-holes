import NULL_AREA_HORIZONTAL_BOX_R2
import NULL_AREA_SPHERE_LABEL_CHART_R3
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.Pi

open Set Filter Function MeasureTheory
namespace EMClassification
noncomputable section

/-- Single horizontal coordinate of the actual three-dimensional
Euclidean written base, preserving Lebesgue measure exactly. -/
def nullAreaBaseSplit (i : Fin 3) : SpaceModel ≃ᵐ (LabelPlane × ℝ) := by
  let e₀ := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  let e₁ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i
  let e₂ := (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  let e₃ : (ℝ × LabelPlane) ≃ᵐ (LabelPlane × ℝ) := MeasurableEquiv.prodComm
  exact (e₀.trans e₁).trans (e₂.trans e₃)

theorem nullAreaBaseSplit_preserving (i : Fin 3) :
    MeasurePreserving (nullAreaBaseSplit i) := by
  have h₀ := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h₁ := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i
  have h₂ := (MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_toLp (Fin 2))
  have h₃ : MeasurePreserving (MeasurableEquiv.prodComm : (ℝ × LabelPlane) ≃ᵐ (LabelPlane × ℝ)) :=
    Measure.measurePreserving_swap
  exact (h₀.trans h₁).trans (h₂.trans h₃)

/-- The actual affine time and spherical 2-coordinate product also
uses unit Jacobian when written in the 3D parameter model. -/
def nullAreaParameterSplit : SpaceModel ≃ᵐ (LabelPlane × ℝ) := nullAreaBaseSplit 0

end
end EMClassification
#print axioms EMClassification.nullAreaBaseSplit_preserving
