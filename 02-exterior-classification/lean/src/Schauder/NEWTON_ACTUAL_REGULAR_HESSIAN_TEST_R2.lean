import TOD4_SCHAUDER_NEWTON_ACTUAL_REGULAR_HESSIAN_LIPSCHITZ_R5
import TOD4_SCHAUDER_NEWTON_ACTUAL_LAPLACE_SOLVE_R3

/-! The actual Newton-convolution Hessian is the limit of smooth
true kernel Hessian integrals at each physical evaluation point.
Two compact-test integrations by parts retain the same source. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators Convolution
noncomputable section

theorem actualNewton_regular_kernel_hessian_test (t : ℝ) (ht : 0<t)
    (φ : SpaceModel→ℝ) (hφ : ContDiff ℝ ∞ φ) (hK : HasCompactSupport φ) (i j : Ix3) :
    (∫ x,graphNewtonRegular t x*graphDir (endUnitAxis i) (graphDir (endUnitAxis j) φ) x)=
      ∫ x,graphNewtonRegularHessian t x i j*φ x := by
  let a := endUnitAxis i
  let b := endUnitAxis j
  let F := graphNewtonRegular t
  let G := fun x=>graphNewtonRegularGradient t x i
  let ψ := graphDir b φ
  have sψ := graphDir_smooth φ b hφ
  have kψ := graphDir_compact φ b hK
  obtain ⟨Cφ,lipφ⟩ := graphActual_compactSmooth_global_lipschitz φ (hφ.of_le (by simp)) hK
  obtain ⟨Cψ,lipψ⟩ := graphActual_compactSmooth_global_lipschitz ψ (sψ.of_le (by simp)) kψ
  have hFirst := actualHorizontal_contact_IBP_one F ψ a
    (Real.toNNReal (graphNewtonScale/t)) Cψ (actualNewton_regular_global_lipschitz _ ht) lipψ kψ
    (fun x=>(actualNewton_regular_differentiates t ht x a).1) (sψ.differentiable (by simp))
  have hread (x : SpaceModel) : fderiv ℝ F x a=G x := actualNewton_regular_axis_differentiates t ht x i
  simp_rw [hread] at hFirst
  have hSecond := actualHorizontal_contact_IBP_one G φ b
    (Real.toNNReal (12*graphNewtonScale*t^(-(3/2):ℝ))) Cφ (actualNewtonRegular_gradient_lipschitz t ht i) lipφ hK
    (fun x=>actualNewtonRegular_gradient_differentiable t ht x i) (hφ.differentiable (by simp))
  have h2 (x : SpaceModel) : fderiv ℝ G x b=graphNewtonRegularHessian t x i j :=
    actualNewtonRegular_hessian_slots t ht x i j
  simp_rw [h2] at hSecond
  change (∫ x,F x*graphDir a ψ x)=_
  change (∫ x,G x*ψ x)= -(∫ x,F x*graphDir a ψ x) at hFirst
  change (∫ x,graphNewtonRegularHessian t x i j*φ x)= -(∫ x,G x*ψ x) at hSecond
  linarith only [hFirst,hSecond]

theorem actualNewton_regular_weighted_limit
    (f : SpaceModel→ℝ) (hf : Continuous f) (hK : HasCompactSupport f) :
    Tendsto (fun n : ℕ=>∫ x,graphNewtonRegular (((n:ℝ)+1)⁻¹) x*f x) atTop
      (𝓝 (∫ x,graphNewtonPotential x*f x)) := by
  let t := fun n : ℕ=>((n:ℝ)+1)⁻¹
  have ht (n : ℕ) : 0<t n := by unfold t; positivity
  have hNat : Tendsto (fun n : ℕ=>(n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hT : Tendsto t atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hNat
  have hOff : ∀ᵐ x ∂(volume : Measure SpaceModel),x≠0 := by
    rw [ae_iff]
    simpa only [not_ne_iff,Set.ofPred_eq_eq_singleton] using measure_singleton (0:SpaceModel)
  have hInt : Integrable (fun x=>graphNewtonPotential x*f x) (volume : Measure SpaceModel) := by
    simpa only [smul_eq_mul] using LocallyIntegrable.integrable_smul_right_of_hasCompactSupport
      actualNewton_potential_locally_integrable hf hK
  change Tendsto (fun n : ℕ=>∫ x,graphNewtonRegular (t n) x*f x) atTop _
  apply tendsto_integral_of_dominated_convergence (fun x=>‖graphNewtonPotential x*f x‖)
  · intro n
    have hC : Continuous (graphNewtonRegular (t n)) :=
      continuous_iff_continuousAt.mpr (fun x=>(actualNewton_regular_differentiates _ (ht n) x 0).1.continuousAt)
    exact (hC.mul hf).aestronglyMeasurable
  · exact hInt.norm
  · intro n
    filter_upwards [hOff] with x hx
    simp only [norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (actualNewton_regular_dominated _ (ht n) x hx 0).1 (abs_nonneg _)
  · filter_upwards [hOff] with x hx
    obtain ⟨H,_,E,_⟩ := actualNewton_regular_limit_off_pole x hx 0
    simpa only [E,Function.comp_def] using (H.tendsto.comp hT).mul (tendsto_const_nhds (x:=f x))

theorem actualNewton_convolution_hessian_same_regular_limit (u : SpaceModel→ℝ)
    (hu : ContDiff ℝ ∞ u) (hK : HasCompactSupport u) (x : SpaceModel) (i j : Ix3) :
    Tendsto (fun n : ℕ=>∫ y,graphNewtonRegularHessian (((n:ℝ)+1)⁻¹) y i j*u (x-y)) atTop
      (𝓝 (graphDir (endUnitAxis i) (graphDir (endUnitAxis j) (graphNewtonConvolution u)) x)) := by
  let A := graphNewtonReflectAt x
  let φ := u ∘ A
  let a := endUnitAxis i
  let b := endUnitAxis j
  let ψ := graphDir a (graphDir b φ)
  let t := fun n : ℕ=>((n:ℝ)+1)⁻¹
  have ht (n : ℕ) : 0<t n := by unfold t; positivity
  have hφ : ContDiff ℝ ∞ φ := hu.comp (graphNewtonReflectAt_smooth x)
  have hU : HasCompactSupport φ := hK.comp_isClosedEmbedding (graphNewtonReflectAt_isometry x).isClosedEmbedding
  have hψ : ContDiff ℝ ∞ ψ := graphDir_smooth _ _ (graphDir_smooth _ _ hφ)
  have hψK : HasCompactSupport ψ := graphDir_compact _ _ (graphDir_compact _ _ hU)
  have hLim := actualNewton_regular_weighted_limit ψ hψ.continuous hψK
  have E (n : ℕ) : (∫ y,graphNewtonRegular (t n) y*ψ y)=
    ∫ y,graphNewtonRegularHessian (t n) y i j*u (x-y) :=
    actualNewton_regular_kernel_hessian_test (t n) (ht n) φ hφ hU i j
  change Tendsto (fun n : ℕ=>∫ y,graphNewtonRegularHessian (t n) y i j*u (x-y)) atTop _
  simp_rw [←E]
  have p : ψ=(fun y=>graphDir a (graphDir b u) (A y)) := by
    let v := graphDir b u
    have p₁ := graphNewtonReflectAt_directional u (hu.of_le (by simp)) x b
    have p₂ := graphNewtonReflectAt_directional v ((graphDir_smooth u b hu).of_le (by simp)) x a
    unfold ψ φ A
    rw [p₁]
    funext y
    have H := congrArg (fun L : SpaceModel→L[ℝ]ℝ=>L a)
      (fderiv_fun_neg (f:=v ∘ graphNewtonReflectAt x) (x:=y))
    change graphDir a (fun z=>-v (graphNewtonReflectAt x z)) y=
      -(graphDir a (v ∘ graphNewtonReflectAt x) y) at H
    change graphDir a (fun z=>-v (graphNewtonReflectAt x z)) y=_
    rw [H,p₂,neg_neg]
  have hD₁ : graphDir b (graphNewtonConvolution u)=graphNewtonConvolution (graphDir b u) :=
    funext fun y=>actualNewton_convolution_directional u b y hK (hu.of_le (by simp))
  have hD₂ := actualNewton_convolution_directional (graphDir b u) a x
    (graphDir_compact u b hK) ((graphDir_smooth u b hu).of_le (by simp))
  rw [hD₁]
  change graphDir a (graphNewtonConvolution (graphDir b u)) x=graphNewtonConvolution (graphDir a (graphDir b u)) x at hD₂
  rw [hD₂]
  have hEq : graphNewtonConvolution (graphDir a (graphDir b u)) x=(∫ y,graphNewtonPotential y*ψ y) := by
    rw [p]
    rfl
  rw [hEq]
  exact hLim

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNewton_regular_kernel_hessian_test
#print axioms EMClassification.Tod4.actualNewton_regular_weighted_limit
#print axioms EMClassification.Tod4.actualNewton_convolution_hessian_same_regular_limit