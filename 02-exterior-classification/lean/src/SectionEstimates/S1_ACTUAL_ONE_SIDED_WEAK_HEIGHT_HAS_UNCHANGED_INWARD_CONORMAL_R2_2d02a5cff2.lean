import TOD4_S1_ACTUAL_SAME_INWARD_CONVOLUTION_HEIGHT_PRICE
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! The clipped extension is only an integration device. Every contributing
sample lies in the genuine open side, where its own height, differentiability
and Fréchet derivative agree with those of the original weak height. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology ContDiff
noncomputable section

theorem actualS1_bounded_extension_of_the_very_same_visible_weak_height
    (u : SpaceModel → ℝ) (s : Set SpaceModel) {L : NNReal} (M : ℝ)
    (M0 : 0 ≤ M) (Lip : LipschitzOnWith L u s) (bound : ∀ z ∈ s, |u z| ≤ M) :
    ∃ U : SpaceModel → ℝ, LipschitzWith L U ∧ EqOn U u s ∧ (∀ z, |U z| ≤ M) ∧
      (∀ z ∈ interior s, fderiv ℝ U z = fderiv ℝ u z) ∧
      (∀ z ∈ interior s, DifferentiableAt ℝ U z → DifferentiableAt ℝ u z) := by
  obtain ⟨g, hg, e⟩ := Lip.extend_real
  let U : SpaceModel → ℝ := fun z => max (-M) (min (g z) M)
  have E : EqOn U u s := by
    intro z Z
    have h := abs_le.mp (bound z Z)
    change max (-M) (min (g z) M) = u z
    rw [← e Z, min_eq_left h.2, max_eq_right h.1]
  have B (z : SpaceModel) : |U z| ≤ M := by
    apply abs_le.mpr
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have Ge (z : SpaceModel) (Z : z ∈ interior s) : U =ᶠ[𝓝 z] u := by
    have N : ∀ᶠ y in 𝓝 z,y∈s := mem_interior_iff_mem_nhds.mp Z
    exact N.mono fun _ Y => E Y
  refine ⟨U, (hg.min_const M).const_max (-M), E, B, ?_, ?_⟩
  · exact fun z Z => (Ge z Z).fderiv_eq
  · exact fun z Z D => D.congr_of_eventuallyEq (Ge z Z).symm

set_option maxHeartbeats 2400000 in
theorem actualS1_the_same_bounded_inward_mollifier_is_smooth_and_differentiates_the_unchanged_height
    (u κ : SpaceModel → ℝ) (s : Set SpaceModel) (k : Ix3) (ε M : ℝ)
    {L : NNReal} (ε0 : 0 < ε) (M0 : 0 ≤ M)
    (Lip : LipschitzOnWith L u s) (bound : ∀ z ∈ s, |u z| ≤ M)
    (K : ContDiff ℝ ∞ κ) (KC : HasCompactSupport κ)
    (pos : ∀ y, 0 ≤ κ y) (mass : (∫ y : SpaceModel, κ y) = 1)
    (support : ∀ y, ε < ‖y‖ → κ y = 0) :
    ∃ U : SpaceModel → ℝ, LipschitzWith L U ∧ EqOn U u s ∧
      ContDiff ℝ ∞ (actualS1InwardMollifiedHeight U κ k ε) ∧
      ∀ x ∈ s, (∀ y, ‖y‖ ≤ ε → actualS1InwardCenter k ε x-y ∈ interior s) →
        (∀ᵐ y ∂(volume : Measure SpaceModel), κ y ≠ 0 →
          DifferentiableAt ℝ u (actualS1InwardCenter k ε x-y)) ∧
        Integrable (fun y : SpaceModel => κ y • fderiv ℝ u (actualS1InwardCenter k ε x-y)) ∧
        HasFDerivAt (actualS1InwardMollifiedHeight U κ k ε)
          (∫ y, κ y • fderiv ℝ u (actualS1InwardCenter k ε x-y)) x ∧
        |actualS1InwardMollifiedHeight U κ k ε x-u x| ≤
          (L : ℝ)*(2*ε*‖endUnitAxis k‖+ε) := by
  obtain ⟨U, UL, UE, UB, UD, UA⟩ :=
    actualS1_bounded_extension_of_the_very_same_visible_weak_height u s M M0 Lip bound
  have ki : Integrable κ := K.continuous.integrable_of_hasCompactSupport KC
  have HS : ContDiff ℝ ∞ (actualS1InwardMollifiedHeight U κ k ε) := by
    have H : ContDiff ℝ ∞
        (MeasureTheory.convolution κ U (ContinuousLinearMap.mul ℝ ℝ) volume) :=
      KC.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
        K UL.continuous.locallyIntegrable
    have C : ContDiff ℝ ∞ (actualS1InwardCenter k ε) :=
      (contDiff_id.add contDiff_const)
    exact H.comp C
  refine ⟨U, UL, UE, HS, ?_⟩
  intro x X inside
  let c := actualS1InwardCenter k ε x
  let F := fun y : SpaceModel => κ y • fderiv ℝ U (c-y)
  let G := fun y : SpaceModel => κ y • fderiv ℝ u (c-y)
  have hP := MeasureTheory.Measure.measurePreserving_sub_left (volume : Measure SpaceModel) c
  have A : ∀ᵐ y ∂(volume : Measure SpaceModel), DifferentiableAt ℝ U (c-y) := by
    have base : ∀ᵐ z ∂(volume : Measure SpaceModel), DifferentiableAt ℝ U z :=
      UL.ae_differentiableAt
    apply ae_of_ae_map hP.measurable.aemeasurable
    rwa [hP.map_eq]
  have FM : AEStronglyMeasurable F volume :=
    ki.aestronglyMeasurable.smul
      ((measurable_fderiv ℝ U).comp hP.measurable).aestronglyMeasurable
  have FI : Integrable F volume := by
    apply (ki.norm.mul_const (L : ℝ)).mono' FM
    apply Eventually.of_forall
    intro y
    change ‖κ y • fderiv ℝ U (c-y)‖ ≤ ‖κ y‖*(L : ℝ)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_fderiv_le_of_lipschitz ℝ UL) (norm_nonneg _)
  have fit (y : SpaceModel) (Y : κ y ≠ 0) : c-y ∈ interior s :=
    inside y (le_of_not_gt fun B => Y (support y B))
  have E : F =ᵐ[volume] G := Eventually.of_forall (fun y => by
    change κ y • fderiv ℝ U (c-y) = κ y • fderiv ℝ u (c-y)
    by_cases Y : κ y = 0
    · simp only [Y, zero_smul]
    · rw [UD _ (fit y Y)])
  have D := actualS1_same_inward_mollifier_has_actual_conormal_average
    U κ k ε UL ki x M UB A FM
  refine ⟨?_, FI.congr E, D.congr_fderiv (integral_congr_ae E), ?_⟩
  · filter_upwards [A] with y Y hy
    exact UA _ (fit y hy) Y
  · rw [← UE X]
    exact actualS1_same_inward_mollifier_uniform_height_error U κ k ε ε0.le
      x UL K.continuous KC pos mass support

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualS1_bounded_extension_of_the_very_same_visible_weak_height
#print axioms EMClassification.Tod4.actualS1_the_same_bounded_inward_mollifier_is_smooth_and_differentiates_the_unchanged_height
