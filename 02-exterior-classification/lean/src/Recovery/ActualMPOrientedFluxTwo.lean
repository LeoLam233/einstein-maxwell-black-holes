import integration_tod3.RecoveryActualDevelopedPotential

/-! Transport the signed two-form *du of the original h to the
same flat developed space. The two arguments are arbitrary true
tangent vectors to a cut, not coordinate unit axes assumed to
agree between charts. A reversal of chart orientation is paid by
the actual determinant sign before comparing surface fluxes. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function MeasureTheory Tod4 SpinClifford PairedGeometry
open scoped Topology ContDiff BigOperators
noncomputable section

def actualRecoveryThreeColumns (n v w : Tangent) : SpinRealMatrix :=
  Matrix.of (fun i j=>(![n i,v i,w i] : Ix3→ℝ) j)

def actualRecoveryFluxTwo (h : SpatialCov2) (u : SpaceModel→ℝ)
    (x : SpaceModel) (s : ℝ) (v w : Tangent) : ℝ :=
  s * (actualRecoveryThreeColumns
    (actualNativeSpatialVolumeCurrent h (actualRecoveryGradient h u) x) v w).det

theorem actual_MP_volume_three_columns_map
    (J : SpinRealMatrix) (n v w : Tangent) :
    actualRecoveryThreeColumns (J.mulVec n) (J.mulVec v) (J.mulVec w)=
      J*actualRecoveryThreeColumns n v w := by
  ext i j
  fin_cases j <;> rfl

theorem actual_MP_volume_three_columns_scale
    (s : ℝ) (n v w : Tangent) :
    (actualRecoveryThreeColumns (s • n) v w).det=
      s*(actualRecoveryThreeColumns n v w).det := by
  rw [Matrix.det_fin_three,Matrix.det_fin_three]
  simp only [actualRecoveryThreeColumns,Matrix.of_apply,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Pi.smul_apply,smul_eq_mul]
  ring

theorem actual_MP_oriented_current_two_euclidean_pullback
    (Y : SpaceModel→SpaceModel) (V : SpaceModel→ℝ) (x : SpaceModel)
    (yv : DifferentiableAt ℝ Y x) (vv : DifferentiableAt ℝ V (Y x))
    (U : IsUnit (actualSpatialJacobian Y x).det)
    (s : ℝ) (sign : s=1 ∨ s= -1) (hs : 0<s*(actualSpatialJacobian Y x).det)
    (v w : Tangent) :
    actualRecoveryFluxTwo (actualNativeSpatialMetricPull actualRecoveryFlatMetric Y) (V ∘ Y)
      x s v w =
    actualRecoveryFluxTwo actualRecoveryFlatMetric V (Y x) 1
      ((actualSpatialJacobian Y x).mulVec v) ((actualSpatialJacobian Y x).mulVec w) := by
  let J := actualSpatialJacobian Y x
  let G := actualRecoveryGradient actualRecoveryFlatMetric V (Y x)
  have h : actualNativeSpatialMetricPull actualRecoveryFlatMetric Y x=J.transpose*J := by
    change J.transpose*1*J=_
    rw [Matrix.mul_one]
  have D : actualHorizontalChartDensity (actualNativeSpatialMetricPull actualRecoveryFlatMetric Y) x=|J.det| := by
    change Real.sqrt (actualNativeSpatialMetricPull actualRecoveryFlatMetric Y x).det=_
    rw [h,Matrix.det_mul,Matrix.det_transpose,←pow_two,Real.sqrt_sq_eq_abs]
  have sD : s*|J.det|=J.det := by
    rcases sign with s1|s2
    · rw [s1,one_mul]
      rw [s1,one_mul] at hs
      exact abs_of_pos hs
    · rw [s2,neg_one_mul]
      rw [s2,neg_one_mul] at hs
      rw [abs_of_neg (neg_pos.mp hs),neg_neg]
  have T : actualRecoveryGradient (actualNativeSpatialMetricPull actualRecoveryFlatMetric Y) (V ∘ Y) x=
      J⁻¹.mulVec G := actual_recovery_flat_gradient_pullback Y V x yv vv U
  have F : actualHorizontalChartDensity actualRecoveryFlatMetric (Y x)=1 := by
    simp [actualHorizontalChartDensity,actualRecoveryFlatMetric]
  have q : J.mulVec (J⁻¹.mulVec G)=G := by
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ U,Matrix.one_mulVec]
  unfold actualRecoveryFluxTwo actualNativeSpatialVolumeCurrent
  rw [D,T,F,one_smul,one_mul,actual_MP_volume_three_columns_scale,←mul_assoc,sD]
  rw [←Matrix.det_mul,←actual_MP_volume_three_columns_map,q]

theorem actual_MP_same_original_signed_flux_two_assembles
    (h : SpatialCov2) (u V : SpaceModel→ℝ) (Y : SpaceModel→SpaceModel) (x : SpaceModel)
    (actualH : actualRecoveryMetric h u x=actualNativeSpatialMetricPull actualRecoveryFlatMetric Y x)
    (actualV : actualRecoveryPotential u=ᶠ[𝓝 x](V ∘ Y))
    (yD : DifferentiableAt ℝ Y x) (vD : DifferentiableAt ℝ V (Y x))
    (U : IsUnit (actualSpatialJacobian Y x).det)
    (s : ℝ) (sign : s=1 ∨ s= -1) (hs : 0<s*(actualSpatialJacobian Y x).det)
    (ud : DifferentiableAt ℝ u x) (sym : ∀ i j,h x i j=h x j i)
    (pos : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h x) v)
    (v w : Tangent) :
    actualRecoveryFluxTwo actualRecoveryFlatMetric V (Y x) 1
      ((actualSpatialJacobian Y x).mulVec v) ((actualSpatialJacobian Y x).mulVec w) =
      -actualRecoveryFluxTwo h u x s v w := by
  let A := actualRecoveryMetric h u
  let B := actualNativeSpatialMetricPull actualRecoveryFlatMetric Y
  have C : actualNativeSpatialVolumeCurrent A (actualRecoveryGradient A (actualRecoveryPotential u)) x=
      -actualNativeSpatialVolumeCurrent h (actualRecoveryGradient h u) x := by
    funext i
    exact actual_recovery_signed_density_gradient h u x ud sym pos i
  have sameCurrent : actualNativeSpatialVolumeCurrent A (actualRecoveryGradient A (actualRecoveryPotential u)) x=
      actualNativeSpatialVolumeCurrent B (actualRecoveryGradient B (V ∘ Y)) x := by
    unfold actualNativeSpatialVolumeCurrent actualHorizontalChartDensity actualRecoveryGradient
    change Real.sqrt (A x).det • ((A x)⁻¹).mulVec (fun i=>normCutSpatialPartial (actualRecoveryPotential u) x i)=
      Real.sqrt (B x).det • ((B x)⁻¹).mulVec (fun i=>normCutSpatialPartial (V ∘ Y) x i)
    have Q (i : Ix3) : normCutSpatialPartial (actualRecoveryPotential u) x i=
        normCutSpatialPartial (V ∘ Y) x i := by
      unfold normCutSpatialPartial
      rw [actualV.fderiv_eq]
    rw [show A x=B x from actualH]
    simp only [Q]
  rw [←actual_MP_oriented_current_two_euclidean_pullback Y V x yD vD U s sign hs]
  unfold actualRecoveryFluxTwo
  change s*(actualRecoveryThreeColumns _ v w).det=_
  rw [←sameCurrent,C]
  rw [←neg_one_smul ℝ (actualNativeSpatialVolumeCurrent h (actualRecoveryGradient h u) x),
    actual_MP_volume_three_columns_scale]
  ring

#print axioms actual_MP_volume_three_columns_map
#print axioms actual_MP_volume_three_columns_scale
#print axioms actual_MP_oriented_current_two_euclidean_pullback
#print axioms actual_MP_same_original_signed_flux_two_assembles
end
end EMClassification.Tod3.Recovery

