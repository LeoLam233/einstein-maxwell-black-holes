import NULL_AREA_PROJECTED_BEAM_EUCLID_WEIGHT_R3

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

/-- Orientation-free change of variables for the same null Gram.
The sign of the chosen null generator is left out of the Jacobian. -/
theorem nullFlux_volume_eq_abs
    (g W : Matrix (Fin 4) (Fin 4) ℝ) (a b c d j h l : ℝ)
    (hW : W.transpose * g * W =
      !![a,b,c,d; b,0,0,0; c,0,j,h; d,0,h,l])
    (hg : g.det ≤ 0) (harea : 0 ≤ j*l-h^2) :
    Real.sqrt |g.det| * |W.det| = |b| * Real.sqrt (j*l-h^2) := by
  have hdet := congrArg Matrix.det hW
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,nullFlux_gram_det] at hdet
  have hsq : (Real.sqrt |g.det| * |W.det|)^2 =
      (|b| * Real.sqrt (j*l-h^2))^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt (abs_nonneg _),Real.sq_sqrt harea]
    simp only [sq_abs,abs_of_nonpos hg]
    calc
      -g.det * W.det ^ 2 = -(W.det * g.det * W.det) := by ring
      _ = b ^ 2 * (j*l-h^2) := by rw [hdet]; ring
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).elim id (fun hv => by
    have ha : 0 ≤ Real.sqrt |g.det| * |W.det| := mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
    have hd : 0 ≤ |b| * Real.sqrt (j*l-h^2) := mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
    linarith only [ha,hd,hv])

theorem nullFluxWrittenProjectedDet_abs (G : Cov2) (z k v w : SpaceTimeModel)
    (hs : ∀ a b, chartB G z a b = chartB G z b a)
    (hk : chartB G z k k = 0) (hv : chartB G z k v = 0) (hw : chartB G z k w = 0)
    (hdet : (G z).det ≤ 0) 
    (hArea : 0 ≤ rayGramDet (chartB G z v v) (chartB G z v w) (chartB G z w w)) :
    let W := nullFluxColumnMatrix k v w
    Real.sqrt |(G z).det| * |(W.submatrix Fin.succ Fin.succ).det| =
      |chartB G z (eAxis 0) k| *
        Real.sqrt (rayGramDet (chartB G z v v) (chartB G z v w) (chartB G z w w)) := by
  let W := nullFluxColumnMatrix k v w
  have hM := nullFluxColumnMatrix_gram G z k v w hs hk hv hw
  have h₀ : W 0 0 = 1 := rfl
  have hrest (i : Fin 3) : W i.succ 0 = 0 := by
    change eAxis 0 i.succ = 0
    simp [eAxis,Fin.succ_ne_zero]
  change Real.sqrt |(G z).det| * |(W.submatrix Fin.succ Fin.succ).det| = _
  rw [← nullFlux_projected_det W h₀ hrest]
  have hArea' : 0 ≤ chartB G z v v * chartB G z w w - (chartB G z v w)^2 := by
    simpa only [rayGramDet,pow_two] using hArea
  simpa only [rayGramDet,pow_two] using nullFlux_volume_eq_abs _ W _ _ _ _ _ _ _ hM hdet hArea'

theorem nullArea_projectedBeam_weight_abs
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
    0 ≤ Δ →
    Real.sqrt |(G (B b)).det| *
      |(fderiv ℝ F (rayParameterFrame b)).det| = |H (eAxis 0) (V 0)| * Real.sqrt Δ := by
  dsimp only
  intro hk hv hw hΔ
  let x := rayParameterFrame b
  have hx : rayParameterFrame.symm x = b := rayParameterFrame.symm_apply_apply b
  -- Replace the differentiation point in the composition by its
  -- exact affine coordinate identity, not by almost-everywhere data.
  have h' : HasFDerivAt (nullAreaGraphProjection ∘ B ∘ rayParameterFrame.symm)
      (nullAreaGraphProjection.comp ((fderiv ℝ B b).comp rayParameterFrame.symm.toContinuousLinearMap)) x := by
    have hJ : HasFDerivAt B (fderiv ℝ B b) (rayParameterFrame.symm x) := hx.symm ▸ hB.hasFDerivAt
    exact nullAreaGraphProjection.hasFDerivAt.comp x (hJ.comp x rayParameterFrame.symm.toContinuousLinearMap.hasFDerivAt)
  rw [h'.fderiv,nullAreaProjectedBeam_det]
  exact nullFluxWrittenProjectedDet_abs _ _ _ _ _ hs hk hv hw hdet.le hΔ

theorem nullArea_projectedBeam_euclid_weight_abs (G : Cov2)
    (P : SpaceModel → SpaceTimeModel) {c : SpaceModel} (hP : DifferentiableAt ℝ P c)
    (hs : ∀ a b, chartB G (P c) a b = chartB G (P c) b a)
    (hdet : (G (P c)).det < 0) :
    let Q := EuclideanSpace.basisFun (Fin 3) ℝ
    let V := fun i => fderiv ℝ P c (Q i)
    let H := chartB G (P c)
    let Δ := rayGramDet (H (V 1) (V 1)) (H (V 1) (V 2)) (H (V 2) (V 2))
    H (V 0) (V 0) = 0 → H (V 0) (V 1) = 0 → H (V 0) (V 2) = 0 →
    0 ≤ Δ →
    let F := nullAreaGraphProjection ∘ P
    Real.sqrt |(G (P c)).det| * |(fderiv ℝ F c).det| =
      |H (eAxis 0) (V 0)| * Real.sqrt Δ := by
  dsimp only
  intro h0 h1 h2 hΔ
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
  have h := nullArea_projectedBeam_weight_abs G B hd.differentiableAt
  have hF : nullAreaGraphProjection ∘ B ∘ rayParameterFrame.symm = nullAreaGraphProjection ∘ P := by
    rw [hEq]
  have hB : B b = P c := congrArg P hb
  dsimp only at h
  rw [hB,hF,hb,hd.fderiv] at h
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] at h
  exact h hs hdet h0 h1 h2 hΔ

end
end EMClassification
#print axioms EMClassification.nullArea_projectedBeam_euclid_weight_abs
