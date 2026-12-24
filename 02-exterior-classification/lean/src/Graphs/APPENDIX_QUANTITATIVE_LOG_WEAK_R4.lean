import TOD4_GRAPH_APPENDIX_QUANTITATIVE_POSITIVITY_R2
import TOD6_HORIZON_ACTUAL_ZERO_FROM_LOG_WEAK_FAMILY_R2

/-! The weak log equation on the actual nested balls produces a
uniform quantitative positive phase factor, including inhomogeneous
terms bounded in the logarithmic equation. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ContDiff RealInnerProductSpace
noncomputable section

theorem actualGraph_quantitative_phase_from_log_weak
    {h σ c M J₀ C : ℝ} (hh : 0<h) (hh₁ : h≤1) (hσ : 0<σ)
    (hc : 0<c) (hM : 0≤M) (hJ : 0≤J₀) (hC : 0≤C) :
    ∃ η>0,η≤1 ∧
      ∀ (v : SpaceModel→ℝ) (Cv : NNReal) (V : ℝ),
      LipschitzWith Cv v → (∀ x,v x∈Icc 0 V) →
      ∀ (AD J : ℝ→ℝ→SpaceModel→SpaceModel) (B : ℝ→ℝ→SpaceModel→ℝ),
        (∀ m > 0, ∀ τ > 0, ∀ t > 0, t ≤ 2*h →
      let μ := (volume : Measure SpaceModel).restrict (closedBall (0:SpaceModel) t)
      let z := fun x => Real.log ((m+τ)/(v x+τ))
      AEStronglyMeasurable (AD m τ) μ ∧
      AEStronglyMeasurable (J m τ) μ ∧ AEStronglyMeasurable (B m τ) μ ∧
      (∃ B₀ : ℝ, ∀ᵐ x ∂μ, |B m τ x| ≤ B₀) ∧
      (∀ᵐ x ∂μ, c*‖fderiv ℝ z x‖^2-C ≤ B m τ x) ∧
      (∀ᵐ x ∂μ, 0 ≤ inner ℝ (AD m τ x) (horizonWrittenDualVector (fderiv ℝ z x)) ∧
        ‖AD m τ x‖ ≤ M*‖fderiv ℝ z x‖ ∧ ‖J m τ x‖ ≤ J₀) ∧
      (∀ (f : SpaceModel → ℝ) (L : NNReal), LipschitzWith L f → (∀ x, 0 ≤ f x) →
        tsupport f ⊆ closedBall 0 t →
        0 ≤ ∫ x, -inner ℝ (AD m τ x+J m τ x) (horizonWrittenDualVector (fderiv ℝ f x))-
          f x*B m τ x ∂μ)) →
      ∀ m>0, ∀ (P : Set SpaceModel),
      let μ := (volume : Measure SpaceModel).restrict (horizonCenteredPhysicalCube h)
      σ*(μ univ).toReal≤(μ P).toReal →
      (∀ᵐ x ∂(μ.restrict P), m≤v x) →
      ∀ x∈ball (0:SpaceModel) (h/4),η*m≤v x := by
  obtain ⟨K₀,hK₀,hCore⟩ := horizon_moser_actual_initial_energy_from_log_weak
  obtain ⟨K₁,hK₁,S,hMoment⟩ := horizon_moser_actual_nested_step_from_log_weak
  let Q := horizonCenteredPhysicalCube h
  have hQ : MeasurableSet Q := by
    change MeasurableSet (Tod3.SpinCompactness.actualSpaceCubeEquiv ⁻¹'
      ((Ioc (-h/2) (-h/2+h) ×ˢ Ioc (-h/2) (-h/2+h)) ×ˢ Ioc (-h/2) (-h/2+h)))
    exact ((measurableSet_Ioc.prod measurableSet_Ioc).prod measurableSet_Ioc).preimage
      Tod3.SpinCompactness.actualSpaceCubeEquiv.measurable
  have hQin := (horizon_centered_physical_cube_ball_bounds hh).2
  let μ₀ := (volume : Measure SpaceModel).restrict (closedBall (0:SpaceModel) (2*h))
  let E := ((C+J₀+(4*M^2/c+J₀)*(2*K₀/(2*h-h))^2)*(μ₀ univ).toReal)/(c/2)
  let A := (C+J₀)/c+J₀^2/c^2+(2+4*M^2/c^2+J₀/c)*(2*K₁)^2
  let F := (S:ℝ)^2*A+(h/2)^2
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hF : 1 ≤ F/(h/2)^2 := by
    apply (le_div_iff₀ (by positivity)).2
    dsimp [F]
    nlinarith only [mul_nonneg (sq_nonneg (S:ℝ)) hA]
  obtain ⟨η,hη,hη₁,hPositive⟩ := actualGraph_uniform_positive_factor_from_real_energies hh hσ hE hF
  refine ⟨η,hη,hη₁,?_⟩
  intro v Cv V hv hV AD J B hData m hm P
  dsimp only
  intro hVol hPhase
  refine hPositive v Cv V m hv hV hm P hVol hPhase ?_ ?_
  · intro τ hτ
    let z := fun x => Real.log ((m+τ)/(v x+τ))
    obtain ⟨Cz,CW,MW,hz,hW,hWb⟩ := horizon_log_shift_and_weight_are_admissible v hv hV hm hτ
    obtain ⟨hAd,hJm,hBm,hBb,hCo,hAc,hWk⟩ := hData m hm τ hτ (2*h) (by positivity) le_rfl
    exact hCore z hz hW hWb (AD m τ) (J m τ) (B m τ) hc hM hJ hC hh.le
      (by linarith) Q hQ hQin hAd hJm hBm hBb hCo hAc hWk
  · intro τ hτ j
    let z := fun x => Real.log ((m+τ)/(v x+τ))
    let W := fun x => 1+max 0 (z x)
    let n := 3^j
    let s := horizonMoserRadius (h/2) (j+1)
    let t := horizonMoserRadius (h/2) j
    let p := horizonMoserP j
    have hq : 0 < h/2 := by positivity
    have hGeom := (horizon_moser_radius_geometry hq).2
    have hst : s < t := (hGeom j).2.1
    have hs : 0 ≤ s := (half_pos hq).le.trans (hGeom (j+1)).1.le
    have ht : 0 < t := (half_pos hq).trans (hGeom j).1
    have hUpper (k : ℕ) : horizonMoserRadius (h/2) k ≤ 3*(h/2)/4 := by
      induction k with
      | zero => exact (horizon_moser_radius_geometry hq).1.le
      | succ k ih => exact (hGeom k).2.1.le.trans ih
    have htM : t ≤ 2*h := (hUpper j).trans (by linarith)
    have hGap : t-s ≤ 1 := by have := hUpper j; change t ≤ _ at this; linarith
    have hn : 0 < n := by dsimp [n]; positivity
    obtain ⟨Cz,CW,MW,hz,hW,hWb⟩ := horizon_log_shift_and_weight_are_admissible v hv hV hm hτ
    obtain ⟨hAd,hJm,hBm,hBb,hCo,hAc,hWk⟩ := hData m hm τ hτ t ht htM
    have hMom := hMoment z hz hW hWb (AD m τ) (J m τ) (B m τ)
      hc hM hJ hC n hn hs hst hGap hAd hJm hBm hBb hCo hAc hWk
    have hp : p = (2:ℝ)*(n:ℝ) := by simp [p,n,horizonMoserP]
    rw [← hp] at hMom
    refine hMom.trans ?_
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (integral_nonneg (fun _ => by positivity)) _)
    apply Real.rpow_le_rpow (by positivity) _ (by rw [hp]; positivity)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (sq_nonneg (h/2))) (by positivity)) (sq_nonneg _)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_quantitative_phase_from_log_weak