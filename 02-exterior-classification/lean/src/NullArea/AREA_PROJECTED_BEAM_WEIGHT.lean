import NULL_AREA_PROJECTED_BEAM_DET_R3

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

/-- The Jacobian used for a branch of the real beam, not a separately
chosen determinant. It reads the screen area in the same metric. -/
theorem nullArea_projectedBeam_weight
    (G : Cov2) (B : (ℝ × LabelPlane) → SpaceTimeModel) {b : ℝ × LabelPlane}
    (hB : DifferentiableAt ℝ B b)
    (hs : ∀ a d, chartB G (B b) a d = chartB G (B b) d a)
    (hdet : (G (B b)).det < 0) :
    let Q := EuclideanSpace.basisFun (Fin 3) ℝ
    let V := fun i => fderiv ℝ B b (rayParameterFrame.symm (Q i))
    let F := nullAreaGraphProjection ∘ B ∘ rayParameterFrame.symm
    let H := chartB G (B b)
    let Δ := rayGramDet (H (V 1) (V 1)) (H (V 1) (V 2)) (H (V 2) (V 2))
    H (V 0) (V 0) = 0 → H (V 0) (V 1) = 0 → H (V 0) (V 2) = 0 →
    0 < H (eAxis 0) (V 0) → 0 ≤ Δ →
      (Real.sqrt |(G (B b)).det| *
        |(fderiv ℝ F (rayParameterFrame b)).det| = H (eAxis 0) (V 0) * Real.sqrt Δ) ∧
      ((fderiv ℝ F (rayParameterFrame b)).det = 0 ↔ Δ = 0) := by
  dsimp only
  intro hk hv hw hp hΔ
  let x := rayParameterFrame b
  have hx : rayParameterFrame.symm x = b := rayParameterFrame.symm_apply_apply b
  -- Replace the differentiation point in the composition by its
  -- exact affine coordinate identity, not by almost-everywhere data.
  have h' : HasFDerivAt (nullAreaGraphProjection ∘ B ∘ rayParameterFrame.symm)
      (nullAreaGraphProjection.comp ((fderiv ℝ B b).comp rayParameterFrame.symm.toContinuousLinearMap)) x := by
    have hJ : HasFDerivAt B (fderiv ℝ B b) (rayParameterFrame.symm x) := hx.symm ▸ hB.hasFDerivAt
    exact nullAreaGraphProjection.hasFDerivAt.comp x (hJ.comp x rayParameterFrame.symm.toContinuousLinearMap.hasFDerivAt)
  rw [h'.fderiv,nullAreaProjectedBeam_det]
  exact ⟨nullFluxWrittenProjectedDet _ _ _ _ _ hs hk hv hw hdet.le hp hΔ,
    nullFluxWrittenProjectedDet_zero_iff _ _ _ _ _ hs hk hv hw hdet hp hΔ⟩

end
end EMClassification
#print axioms EMClassification.nullArea_projectedBeam_weight
