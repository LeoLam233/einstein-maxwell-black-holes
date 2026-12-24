import NULL_AREA_PROJECTED_BEAM_WEIGHT

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

/-- Direct read in the single Euclidean parameter function used in
actual physical coordinates, with the unit-volume affine time and
spherical axes retained. -/
theorem nullArea_projectedBeam_euclid_weight (G : Cov2)
    (P : SpaceModel → SpaceTimeModel) {c : SpaceModel} (hP : DifferentiableAt ℝ P c)
    (hs : ∀ a b, chartB G (P c) a b = chartB G (P c) b a)
    (hdet : (G (P c)).det < 0) :
    let Q := EuclideanSpace.basisFun (Fin 3) ℝ
    let V := fun i => fderiv ℝ P c (Q i)
    let H := chartB G (P c)
    let Δ := rayGramDet (H (V 1) (V 1)) (H (V 1) (V 2)) (H (V 2) (V 2))
    H (V 0) (V 0) = 0 → H (V 0) (V 1) = 0 → H (V 0) (V 2) = 0 →
    0 < H (eAxis 0) (V 0) → 0 ≤ Δ →
    let F := nullAreaGraphProjection ∘ P
    (Real.sqrt |(G (P c)).det| * |(fderiv ℝ F c).det| =
      H (eAxis 0) (V 0) * Real.sqrt Δ) ∧
    ((fderiv ℝ F c).det = 0 ↔ Δ = 0) := by
  dsimp only
  intro h0 h1 h2 hv hΔ
  let b := rayParameterFrame.symm c
  let B := P ∘ rayParameterFrame
  have hb : rayParameterFrame b = c := rayParameterFrame.apply_symm_apply c
  have hEq : B ∘ rayParameterFrame.symm = P := by
    funext x
    change P (rayParameterFrame (rayParameterFrame.symm x)) = P x
    rw [rayParameterFrame.apply_symm_apply]
  have hP' : HasFDerivAt P (fderiv ℝ P c) (rayParameterFrame b) := by
    rw [hb]
    exact hP.hasFDerivAt
  have hd : HasFDerivAt B ((fderiv ℝ P c).comp rayParameterFrame.toContinuousLinearMap) b :=
    hP'.comp b rayParameterFrame.toContinuousLinearMap.hasFDerivAt
  have h := nullArea_projectedBeam_weight G B hd.differentiableAt
  have hF : nullAreaGraphProjection ∘ B ∘ rayParameterFrame.symm = nullAreaGraphProjection ∘ P := by
    rw [hEq]
  have hB : B b = P c := congrArg P hb
  dsimp only at h
  rw [hB,hF,hb,hd.fderiv] at h
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] at h
  exact h hs hdet h0 h1 h2 hv hΔ

end
end EMClassification
#print axioms EMClassification.nullArea_projectedBeam_euclid_weight
