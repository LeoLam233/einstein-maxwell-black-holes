import TOD4_SCHAUDER_NEWTON_ACTUAL_LAPLACE_DISTRIBUTION_R3

/-! C30R actual Green solve: the same convolution is smooth, and
its true full Laplace trace equals the original compact source.
Both derivatives of the reflected-and-translated test are read
with the exact two affine minus signs. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators Convolution
noncomputable section

def graphNewtonReflectAt (x : SpaceModel) (y : SpaceModel) : SpaceModel := x-y

theorem graphNewtonReflectAt_isometry (x : SpaceModel) : Isometry (graphNewtonReflectAt x) := by
  apply Isometry.of_dist_eq
  intro y z
  simp only [graphNewtonReflectAt,dist_eq_norm]
  rw [show x-y-(x-z)=z-y by abel,norm_sub_rev]

theorem graphNewtonReflectAt_smooth (x : SpaceModel) :
    ContDiff ℝ ∞ (graphNewtonReflectAt x) := contDiff_const.sub contDiff_id

theorem graphNewtonReflectAt_directional
    (u : SpaceModel→ℝ) (hu : ContDiff ℝ 1 u) (x a : SpaceModel) :
    graphDir a (u ∘ graphNewtonReflectAt x)=fun y=>-graphDir a u (graphNewtonReflectAt x y) := by
  funext y
  let f := graphNewtonReflectAt x
  have hF : HasFDerivAt f (-(ContinuousLinearMap.id ℝ SpaceModel)) y :=
    (hasFDerivAt_const x y).sub (hasFDerivAt_id y) |>.congr_fderiv (by rw [zero_sub])
  have q := ((hu.differentiable one_ne_zero (f y)).hasFDerivAt.comp y hF).fderiv
  have E := congrArg (fun A : SpaceModel→L[ℝ]ℝ=>A a) q
  change fderiv ℝ (u ∘ f) y a=(fderiv ℝ u (f y)) ((-(ContinuousLinearMap.id ℝ SpaceModel)) a) at E
  simpa only [f,graphDir,neg_apply,ContinuousLinearMap.id_apply,map_neg] using E

theorem graphNewtonReflectAt_laplacian
    (u : SpaceModel→ℝ) (hu : ContDiff ℝ ∞ u) (x y : SpaceModel) :
    graphNewtonScalarLaplace (u ∘ graphNewtonReflectAt x) y=
      graphNewtonScalarLaplace u (graphNewtonReflectAt x y) := by
  unfold graphNewtonScalarLaplace
  apply Finset.sum_congr rfl
  intro i _
  let a := endUnitAxis i
  have h₁ := graphNewtonReflectAt_directional u (hu.of_le (by simp)) x a
  have h₂ := graphNewtonReflectAt_directional (graphDir a u)
    ((graphDir_smooth u a hu).of_le (by simp)) x a
  rw [h₁]
  have d := congrArg (fun A : SpaceModel→L[ℝ]ℝ=>A a)
    (fderiv_fun_neg (f:=graphDir a u ∘ graphNewtonReflectAt x) (x:=y))
  change graphDir a (fun z=>-graphDir a u (graphNewtonReflectAt x z)) y =
    (-fderiv ℝ (graphDir a u ∘ graphNewtonReflectAt x) y) a at d
  change graphDir a (fun z=>-graphDir a u (graphNewtonReflectAt x z)) y=_
  rw [d,neg_apply]
  change -(graphDir a (graphDir a u ∘ graphNewtonReflectAt x) y)=_
  rw [h₂,neg_neg]

theorem actualNewton_convolution_solves_laplace
    (u : SpaceModel→ℝ) (hu : ContDiff ℝ ∞ u) (hU : HasCompactSupport u) (x : SpaceModel) :
    graphNewtonScalarLaplace (graphNewtonConvolution u) x=u x := by
  let A := graphNewtonReflectAt x
  let φ := u ∘ A
  have hA := graphNewtonReflectAt_isometry x
  have hΦ : ContDiff ℝ ∞ φ := hu.comp (graphNewtonReflectAt_smooth x)
  have hK : HasCompactSupport φ := hU.comp_isClosedEmbedding hA.isClosedEmbedding
  have H := actualNewton_fundamental_laplace_test φ hΦ hK
  have h0 : φ 0=u x := by simp [φ,A,graphNewtonReflectAt]
  rw [h0] at H
  have hRead (y : SpaceModel) : graphNewtonScalarLaplace φ y=
      ∑ i : Ix3,graphDir (endUnitAxis i) (graphDir (endUnitAxis i) u) (A y) :=
    graphNewtonReflectAt_laplacian u hu x y
  simp_rw [hRead,Finset.mul_sum] at H
  let f (i : Ix3) := graphDir (endUnitAxis i) (graphDir (endUnitAxis i) u)
  have I (i : Ix3) : Integrable (fun y=>graphNewtonPotential y*f i (A y)) (volume : Measure SpaceModel) := by
    have c : Continuous (f i ∘ A) :=
      ((graphDir_smooth _ _ (graphDir_smooth u _ hu)).continuous.comp hA.continuous)
    have s : HasCompactSupport (f i ∘ A) :=
      (graphDir_compact _ _ (graphDir_compact u _ hU)).comp_isClosedEmbedding hA.isClosedEmbedding
    simpa only [smul_eq_mul,Function.comp_apply] using
      actualNewton_potential_locally_integrable.integrable_smul_right_of_hasCompactSupport c s
  change (∫ y,∑ i : Ix3,graphNewtonPotential y*f i (A y))=u x at H
  rw [integral_finsetSum _ (fun i _=>I i)] at H
  rw [←H]
  unfold graphNewtonScalarLaplace
  apply Finset.sum_congr rfl
  intro i _
  let a := endUnitAxis i
  have h₁ : graphDir a (graphNewtonConvolution u)=graphNewtonConvolution (graphDir a u) :=
    funext fun y=>actualNewton_convolution_directional u a y hU (hu.of_le (by simp))
  rw [h₁]
  have h₂ := actualNewton_convolution_directional (graphDir a u) a x
    (graphDir_compact u a hU) ((graphDir_smooth u a hu).of_le (by simp))
  change graphDir a (graphNewtonConvolution (graphDir a u)) x=graphNewtonConvolution (f i) x at h₂
  rw [h₂]
  rfl

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.graphNewtonReflectAt_directional
#print axioms EMClassification.Tod4.graphNewtonReflectAt_laplacian
#print axioms EMClassification.Tod4.actualNewton_convolution_solves_laplace
