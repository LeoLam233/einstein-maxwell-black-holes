import TOD6_HORIZON_ACTUAL_CORNER_PHYSICAL_CONORMAL_CONTINUOUS_AFFINE
open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- The explicit continued height inequality is differentiated in
the original ambient written frame, not after an arbitrary change
of sign or scale of its normal. The upper inequality uses the
negative of the same normal convention. -/
theorem original_corner_written_height_inequalities_exact_ambient_conormals
    (L : (ℝ × SpaceModel) ≃L[ℝ] SpaceTimeModel)
    (z₀ z : SpaceTimeModel) (b : SpaceModel → ℝ)
    (hB : DifferentiableAt ℝ b (L.symm (z-z₀)).2) :
    let τ := fun w : SpaceTimeModel => (L.symm (w-z₀)).1
    let x := fun w : SpaceTimeModel => (L.symm (w-z₀)).2
    HasFDerivAt (fun w => τ w-b (x w))
      (originalCornerAmbientConormal L (fderiv ℝ b (x z))) z ∧
    HasFDerivAt (fun w => b (x w)-τ w)
      (-originalCornerAmbientConormal L (fderiv ℝ b (x z))) z := by
  dsimp only
  let J := L.symm.toContinuousLinearMap
  let P := (ContinuousLinearMap.fst ℝ ℝ SpaceModel).comp J
  let Q := (ContinuousLinearMap.snd ℝ ℝ SpaceModel).comp J
  have hJ : HasFDerivAt (fun w => L.symm (w-z₀)) J z := by
    have h := (J.hasFDerivAt : HasFDerivAt J J z).sub_const (J z₀)
    have hEq : (fun w => L.symm (w-z₀)) = (fun w => J w - J z₀) := by
      funext w
      exact map_sub J w z₀
    rw [hEq]
    exact h
  have hτ := (ContinuousLinearMap.fst ℝ ℝ SpaceModel).hasFDerivAt.comp z hJ
  have hx := (ContinuousLinearMap.snd ℝ ℝ SpaceModel).hasFDerivAt.comp z hJ
  have hb := hB.hasFDerivAt.comp z hx
  have hRead : P - (fderiv ℝ b (L.symm (z-z₀)).2).comp Q =
      originalCornerAmbientConormal L (fderiv ℝ b (L.symm (z-z₀)).2) := by
    ext u
    rfl
  constructor
  · rw [←hRead]
    exact hτ.sub hb
  · rw [←hRead,neg_sub]
    exact hb.sub hτ

end
end EMClassification
#print axioms EMClassification.original_corner_written_height_inequalities_exact_ambient_conormals