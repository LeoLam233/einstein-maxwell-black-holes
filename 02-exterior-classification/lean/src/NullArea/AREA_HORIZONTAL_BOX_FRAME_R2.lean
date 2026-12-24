import NULL_AREA_BASE_COORDINATE_SPLIT_R4
import NULL_AREA_BOX_FRAME_R2

open Set Filter Function MeasureTheory
namespace EMClassification
noncomputable section

/-- The exact unit future-vertical affine frame has no additional
Lebesgue factor when volume is separated into a real time and three
base coordinates. Any Lorentz metric weight is kept separately. -/
theorem nullArea_fluxBoxFrame_symm_measurePreserving :
    MeasurePreserving ((fluxBoxFrame 1 (by norm_num)).symm : SpaceTimeModel → ℝ × SpaceModel) := by
  have h₀ := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4)
  have h₁ := volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) (0:Fin 4)
  let e₂ := (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
  have h₂ : MeasurePreserving e₂ :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_toLp (Fin 3))
  have h := (h₀.trans h₁).trans h₂
  convert h using 1
  funext x
  change ((1:ℝ)*x 0,WithLp.toLp 2 (fun j : Fin 3 => x j.succ)) =
    (x 0,WithLp.toLp 2 (fun j : Fin 3 => x j.succ))
  rw [one_mul]

/-- Fubini rearranges physical vertical and real horizontal frame
coordinates without a second Jacobian. -/
def nullAreaHorizontalBoxFrame (i : Fin 3) : SpaceTimeModel ≃ᵐ (LabelPlane × ℝ) × ℝ :=
  let e := (fluxBoxFrame 1 (by norm_num)).symm.toHomeomorph.toMeasurableEquiv
  let f : (ℝ × SpaceModel) ≃ᵐ (SpaceModel × ℝ) := MeasurableEquiv.prodComm
  (e.trans f).trans ((nullAreaBaseSplit i).prodCongr (MeasurableEquiv.refl ℝ))

theorem nullAreaHorizontalBoxFrame_preserving (i : Fin 3) :
    MeasurePreserving (nullAreaHorizontalBoxFrame i) := by
  let e := (fluxBoxFrame 1 (by norm_num)).symm.toHomeomorph.toMeasurableEquiv
  let f : (ℝ × SpaceModel) ≃ᵐ (SpaceModel × ℝ) := MeasurableEquiv.prodComm
  have he : MeasurePreserving e := nullArea_fluxBoxFrame_symm_measurePreserving
  have hf : MeasurePreserving f := Measure.measurePreserving_swap
  exact (he.trans hf).trans ((nullAreaBaseSplit_preserving i).prod (MeasurePreserving.id volume))

end
end EMClassification
#print axioms EMClassification.nullArea_fluxBoxFrame_symm_measurePreserving
#print axioms EMClassification.nullAreaHorizontalBoxFrame_preserving
