import TOD6_HORIZON_SCALED_MOLLIFICATION_R3

open Set Filter Function MeasureTheory Metric
open scoped Topology
namespace EMClassification
noncomputable section

/-- Uniform compact support with no leakage across the admissible
test box; the center is arbitrary in the same Euclidean chart. -/
theorem horizonScaledMollification_eq_zero_outside
    (f K : SpaceModel → ℝ) (x₀ : SpaceModel) {R M r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ y, R < ‖y-x₀‖ → f y = 0)
    (hK : ∀ z, M < ‖z‖ → K z = 0)
    {x : SpaceModel} (hx : R+r*M < ‖x-x₀‖) :
    horizonScaledMollification f K r x = 0 := by
  unfold horizonScaledMollification
  apply integral_eq_zero_of_ae
  apply Eventually.of_forall
  intro z
  change f (x-r • z)*K z = 0
  by_cases hz : M < ‖z‖
  · rw [hK z hz,mul_zero]
  · have hle := mul_le_mul_of_nonneg_left (le_of_not_gt hz) hr
    have h : ‖x-x₀‖ ≤ ‖x-r • z-x₀‖+r*‖z‖ := by
      calc
        ‖x-x₀‖ = ‖(x-r • z-x₀)+r • z‖ := by congr 1; abel
        _ ≤ _ := by simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr] using
          norm_add_le (x-r • z-x₀) (r • z)
    have hLt : R < ‖x-r • z-x₀‖ := by linarith
    rw [hf _ hLt,zero_mul]

theorem horizonScaledMollification_compactly_supported
    (f K : SpaceModel → ℝ) (x₀ : SpaceModel) {R M r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ y, R < ‖y-x₀‖ → f y = 0)
    (hK : ∀ z, M < ‖z‖ → K z = 0) :
    tsupport (horizonScaledMollification f K r) ⊆ closedBall x₀ (R+r*M) ∧
      HasCompactSupport (horizonScaledMollification f K r) := by
  have hs : Function.support (horizonScaledMollification f K r) ⊆ closedBall x₀ (R+r*M) := by
    intro x hx
    by_contra h
    have h' : R+r*M < ‖x-x₀‖ := by
      have hn : ¬ dist x x₀ ≤ R+r*M := h
      simpa only [dist_eq_norm] using lt_of_not_ge hn
    exact hx (horizonScaledMollification_eq_zero_outside f K x₀ hr hf hK h')
  have hts : tsupport (horizonScaledMollification f K r) ⊆ closedBall x₀ (R+r*M) :=
    closure_minimal hs isClosed_closedBall
  exact ⟨hts,(isCompact_closedBall x₀ _).of_isClosed_subset isClosed_closure hts⟩

theorem horizonScaledMollification_fderiv_zero_outside
    (f K : SpaceModel → ℝ) (x₀ : SpaceModel) {R M r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ y, R < ‖y-x₀‖ → f y = 0)
    (hK : ∀ z, M < ‖z‖ → K z = 0)
    {x : SpaceModel} (hx : R+r*M < ‖x-x₀‖) :
    fderiv ℝ (horizonScaledMollification f K r) x = 0 := by
  have hc : ContinuousAt (fun u : SpaceModel => ‖u-x₀‖) x :=
    (continuous_norm.comp (continuous_id.sub continuous_const)).continuousAt
  have hN : ∀ᶠ u in 𝓝 x, R+r*M < ‖u-x₀‖ :=
    hc.tendsto.eventually (Ioi_mem_nhds hx)
  exact (hasFDerivAt_zero_of_eventually_const 0 (hN.mono fun _ h =>
    horizonScaledMollification_eq_zero_outside f K x₀ hr hf hK h)).fderiv

end
end EMClassification
#print axioms EMClassification.horizonScaledMollification_eq_zero_outside
#print axioms EMClassification.horizonScaledMollification_compactly_supported
#print axioms EMClassification.horizonScaledMollification_fderiv_zero_outside
