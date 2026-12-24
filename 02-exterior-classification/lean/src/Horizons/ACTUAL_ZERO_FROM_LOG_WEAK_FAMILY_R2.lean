import TOD6_HORIZON_MOSER_ACTUAL_ZERO_FROM_ENERGIES
import TOD6_HORIZON_MOSER_ACTUAL_NESTED_STEP_FROM_WEAK_R3
import TOD6_HORIZON_MOSER_ACTUAL_INITIAL_FROM_WEAK_R3
import TOD6_HORIZON_ACTUAL_LOG_WEAK_TEST_ON_BALL
import TOD6_HORIZON_LOG_VECTOR_DATA_BOUNDED_R3

open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ContDiff RealInnerProductSpace
namespace EMClassification
noncomputable section

theorem horizon_actual_zero_from_log_weak_family
    (v : SpaceModel → ℝ) {Cv : NNReal} (hv : LipschitzWith Cv v) {V h : ℝ}
    (hV : ∀ x, v x ∈ Icc 0 V) (h₀ : v 0 = 0) (hh : 0 < h) (hh₁ : h ≤ 1)
    {c M J₀ C : ℝ} (hc : 0 < c) (hM : 0 ≤ M) (hJ : 0 ≤ J₀) (hC : 0 ≤ C)
    (AD J : ℝ → ℝ → SpaceModel → SpaceModel) (B : ℝ → ℝ → SpaceModel → ℝ)
    (hData : ∀ m > 0, ∀ τ > 0, ∀ t > 0, t ≤ 2*h →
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
          f x*B m τ x ∂μ)) :
    EqOn v 0 (ball (0:SpaceModel) (h/4)) := by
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
  apply horizon_moser_actual_zero_from_uniform_energies v hv hV h₀ hh hE hF
  · intro m hm τ hτ
    let z := fun x => Real.log ((m+τ)/(v x+τ))
    obtain ⟨Cz,CW,MW,hz,hW,hWb⟩ := horizon_log_shift_and_weight_are_admissible v hv hV hm hτ
    obtain ⟨hAd,hJm,hBm,hBb,hCo,hAc,hWk⟩ := hData m hm τ hτ (2*h) (by positivity) le_rfl
    exact hCore z hz hW hWb (AD m τ) (J m τ) (B m τ) hc hM hJ hC hh.le
      (by linarith) Q hQ hQin hAd hJm hBm hBb hCo hAc hWk
  · intro m hm τ hτ j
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
end EMClassification
#print axioms EMClassification.horizon_actual_zero_from_log_weak_family
