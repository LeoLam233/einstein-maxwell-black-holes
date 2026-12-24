import TOD4_SCHAUDER_NEWTON_ACTUAL_REGULAR_LIPSCHITZ_R2
import TOD4_SCHAUDER_NEWTON_ACTUAL_POLE_INTEGRABLE_R7

/-! The genuine distributional first derivative of N and the
unnormalized ΔN=δ₀ test identity. The smoothed radial N_t is used
only to justify integration through the actual pole. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators ENNReal
noncomputable section

theorem actualNewton_distributional_gradient
    (φ : SpaceModel→ℝ) (hφ : ContDiff ℝ ∞ φ) (hK : HasCompactSupport φ) (i : Ix3) :
    (∫ x,graphNewtonPotential x*graphDir (endUnitAxis i) φ x)=
      -(∫ x,graphNewtonGradient x i*φ x) := by
  let a := endUnitAxis i
  let Dφ := graphDir a φ
  let t := fun n : ℕ => ((n:ℝ)+1)⁻¹
  have ht (n : ℕ) : 0<t n := by unfold t; positivity
  have hNat : Tendsto (fun n : ℕ=>(n:ℝ)+1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hT : Tendsto t atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hNat
  have hOff : ∀ᵐ x ∂(volume : Measure SpaceModel),x≠0 := by
    rw [ae_iff]
    simpa only [not_ne_iff,Set.ofPred_eq_eq_singleton] using measure_singleton (0:SpaceModel)
  have hDφ : Continuous Dφ := (graphDir_smooth φ a hφ).continuous
  have hKDφ : HasCompactSupport Dφ := graphDir_compact φ a hK
  have hIntN : Integrable (fun x=>graphNewtonPotential x*Dφ x) (volume : Measure SpaceModel) := by
    simpa only [smul_eq_mul] using actualNewton_potential_locally_integrable.integrable_smul_right_of_hasCompactSupport
      hDφ hKDφ
  have hIntG : Integrable (fun x=>graphNewtonGradient x i*φ x) (volume : Measure SpaceModel) := by
    simpa only [smul_eq_mul] using (actualNewton_gradient_locally_integrable i).integrable_smul_right_of_hasCompactSupport
      hφ.continuous hK
  have hReg (n : ℕ) : Continuous (graphNewtonRegular (t n)) :=
    continuous_iff_continuousAt.mpr (fun x=>(actualNewton_regular_differentiates (t n) (ht n) x 0).1.continuousAt)
  have hRegG (n : ℕ) : Continuous (fun x=>graphNewtonRegularGradient (t n) x i) := by
    let P : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) i
    have hQ : Continuous graphNewtonQ := by
      rw [show graphNewtonQ=(fun y : SpaceModel=>‖y‖^2) from funext graphNewtonQ_norm]
      exact continuous_norm.pow 2
    have c : Continuous (fun x=> (graphNewtonQ x+t n)^(-(3/2):ℝ)) :=
      (hQ.add continuous_const).rpow_const (fun x=>Or.inl
        ((add_pos_of_nonneg_of_pos (actualNewtonQ_nonnegative x) (ht n))).ne')
    exact (continuous_const.mul c).mul P.continuous
  have M₁ : Tendsto (fun n=>∫ x,graphNewtonRegular (t n) x*Dφ x) atTop
      (𝓝 (∫ x,graphNewtonPotential x*Dφ x)) := by
    apply tendsto_integral_of_dominated_convergence (fun x=>‖graphNewtonPotential x*Dφ x‖)
    · exact fun n=>((hReg n).mul hDφ).aestronglyMeasurable
    · exact hIntN.norm
    · intro n
      filter_upwards [hOff] with x hx
      simp only [norm_mul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (actualNewton_regular_dominated (t n) (ht n) x hx i).1 (abs_nonneg _)
    · filter_upwards [hOff] with x hx
      obtain ⟨H,_,hEq,_⟩ := actualNewton_regular_limit_off_pole x hx i
      simpa only [hEq,Function.comp_def] using (H.tendsto.comp hT).mul (tendsto_const_nhds (x:=Dφ x))
  have M₂ : Tendsto (fun n=>∫ x,graphNewtonRegularGradient (t n) x i*φ x) atTop
      (𝓝 (∫ x,graphNewtonGradient x i*φ x)) := by
    apply tendsto_integral_of_dominated_convergence (fun x=>‖graphNewtonGradient x i*φ x‖)
    · exact fun n=>((hRegG n).mul hφ.continuous).aestronglyMeasurable
    · exact hIntG.norm
    · intro n
      filter_upwards [hOff] with x hx
      simp only [norm_mul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (actualNewton_regular_dominated (t n) (ht n) x hx i).2 (abs_nonneg _)
    · filter_upwards [hOff] with x hx
      obtain ⟨_,H,_,hEq⟩ := actualNewton_regular_limit_off_pole x hx i
      simpa only [hEq,Function.comp_def] using (H.tendsto.comp hT).mul (tendsto_const_nhds (x:=φ x))
  obtain ⟨B,hB⟩ := graphActual_compactSmooth_global_lipschitz φ (hφ.of_le (by simp)) hK
  have H (n : ℕ) : (∫ x,graphNewtonRegular (t n) x*Dφ x)=
      -(∫ x,graphNewtonRegularGradient (t n) x i*φ x) := by
    have J := actualHorizontal_contact_IBP_one (graphNewtonRegular (t n)) φ a
      (Real.toNNReal (graphNewtonScale/t n)) B (actualNewton_regular_global_lipschitz _ (ht n)) hB hK
      (fun x=>(actualNewton_regular_differentiates _ (ht n) x a).1)
      (hφ.differentiable (by simp))
    simp_rw [a,actualNewton_regular_axis_differentiates _ (ht n)] at J
    change (∫ x,graphNewtonRegularGradient (t n) x i*φ x) =
      -(∫ x,graphNewtonRegular (t n) x*Dφ x) at J
    linarith only [J]
  have ev : (fun n=>∫ x,graphNewtonRegular (t n) x*Dφ x)=fun n=>-(∫ x,graphNewtonRegularGradient (t n) x i*φ x) :=
    funext H
  rw [ev] at M₁
  exact tendsto_nhds_unique M₁ M₂.neg

def graphNewtonScalarLaplace (φ : SpaceModel→ℝ) (x : SpaceModel) : ℝ :=
  ∑ i : Ix3,graphDir (endUnitAxis i) (graphDir (endUnitAxis i) φ) x

theorem actualNewton_fundamental_laplace_test
    (φ : SpaceModel→ℝ) (hφ : ContDiff ℝ ∞ φ) (hK : HasCompactSupport φ) :
    (∫ x,graphNewtonPotential x*graphNewtonScalarLaplace φ x)=φ 0 := by
  let f (i : Ix3) := graphDir (endUnitAxis i) φ
  have s (i : Ix3) : ContDiff ℝ ∞ (f i) := graphDir_smooth φ _ hφ
  have k (i : Ix3) : HasCompactSupport (f i) := graphDir_compact φ _ hK
  have I (i : Ix3) : Integrable (fun x=>graphNewtonPotential x*graphDir (endUnitAxis i) (f i) x) := by
    simpa only [smul_eq_mul] using actualNewton_potential_locally_integrable.integrable_smul_right_of_hasCompactSupport
      (graphDir_smooth _ _ (s i)).continuous (graphDir_compact _ _ (k i))
  have J (i : Ix3) : Integrable (fun x=>graphNewtonGradient x i*f i x) := by
    simpa only [smul_eq_mul] using (actualNewton_gradient_locally_integrable i).integrable_smul_right_of_hasCompactSupport
      (s i).continuous (k i)
  have R (i : Ix3) := actualNewton_distributional_gradient (f i) (s i) (k i) i
  have H := actualNewton_weak_unit_pole φ (hφ.of_le (by simp)) hK
  change -(∫ x,∑ i : Ix3,graphNewtonGradient x i*f i x)=φ 0 at H
  rw [integral_finsetSum _ (fun i _=>J i),←Finset.sum_neg_distrib] at H
  change (∫ x,graphNewtonPotential x*(∑ i : Ix3,graphDir (endUnitAxis i) (f i) x))=φ 0
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _=>I i),←H]
  exact Finset.sum_congr rfl (fun i _=>R i)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNewton_distributional_gradient
#print axioms EMClassification.Tod4.actualNewton_fundamental_laplace_test
