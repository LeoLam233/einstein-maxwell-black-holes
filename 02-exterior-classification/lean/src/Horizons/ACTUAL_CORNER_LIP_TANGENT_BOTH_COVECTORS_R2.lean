import TOD6_HORIZON_ACTUAL_CORNER_PHYSICAL_CONORMAL_CONTINUOUS_AFFINE
import TOD6_HORIZON_ACTUAL_CORNER_PHYSICAL_CONORMAL_ZERO_EXACT_TANGENT

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Original corner time agrees with both actual continued heights
on the lip; differentiating that exact equality places each actual
edge tangent in both physical conormal kernels. -/
theorem horizon_corner_original_lip_tangent_in_both_exact_kernels
    (L : (ℝ × SpaceModel) ≃L[ℝ] SpaceTimeModel) (z : SpaceTimeModel)
    (b₁ b₂ : SpaceModel → ℝ) (X : Y → SpaceModel) (u : Y → ℝ) (y : Y)
    (hX : DifferentiableAt ℝ X y) (hu : DifferentiableAt ℝ u y)
    (hb₁ : DifferentiableAt ℝ b₁ (X y)) (hb₂ : DifferentiableAt ℝ b₂ (X y))
    (h₁ : u =ᶠ[𝓝 y] (b₁ ∘ X)) (h₂ : u =ᶠ[𝓝 y] (b₂ ∘ X))
    (w : Y) :
    let V := fderiv ℝ (fun s => z+L (u s,X s)) y w
    originalCornerAmbientConormal L (fderiv ℝ b₁ (X y)) V = 0 ∧
      originalCornerAmbientConormal L (fderiv ℝ b₂ (X y)) V = 0 := by
  dsimp only
  have hD₁ : fderiv ℝ u y = (fderiv ℝ b₁ (X y)).comp (fderiv ℝ X y) :=
    h₁.fderiv_eq.trans (hb₁.hasFDerivAt.comp y hX.hasFDerivAt).fderiv
  have hD₂ : fderiv ℝ u y = (fderiv ℝ b₂ (X y)).comp (fderiv ℝ X y) :=
    h₂.fderiv_eq.trans (hb₂.hasFDerivAt.comp y hX.hasFDerivAt).fderiv
  have hV := ((L.hasFDerivAt.comp y (hu.hasFDerivAt.prodMk hX.hasFDerivAt)).const_add z).fderiv
  have hV' : fderiv ℝ (fun s => z+L (u s,X s)) y =
      L.toContinuousLinearMap.comp ((fderiv ℝ u y).prod (fderiv ℝ X y)) := hV
  rw [hV']
  change (L.symm (L (fderiv ℝ u y w,fderiv ℝ X y w))).1 -
      fderiv ℝ b₁ (X y) (L.symm (L (fderiv ℝ u y w,fderiv ℝ X y w))).2 = 0 ∧
    (L.symm (L (fderiv ℝ u y w,fderiv ℝ X y w))).1 -
      fderiv ℝ b₂ (X y) (L.symm (L (fderiv ℝ u y w,fderiv ℝ X y w))).2 = 0
  simp only [L.symm_apply_apply]
  exact ⟨sub_eq_zero.mpr (congrArg (fun d : Y →L[ℝ] ℝ => d w) hD₁),
    sub_eq_zero.mpr (congrArg (fun d : Y →L[ℝ] ℝ => d w) hD₂)⟩

end
end EMClassification
#print axioms EMClassification.horizon_corner_original_lip_tangent_in_both_exact_kernels
