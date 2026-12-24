import TOD6_HORIZON_OPERATOR_BETWEEN_FRAMES_R2
import TOD6_HORIZON_FRAME_EVENTUAL_BOUND_R2
import TOD6_HORIZON_GAMMA_ESCAPE

open Set Filter Function
open scoped Topology BigOperators
namespace EMClassification
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Exact transfer from physical differential norms to the growing
boost scale in moving Lorentz frames. All identities are only
eventual, since early returned points need not be in this chart. -/
theorem horizon_actual_return_gamma_escape
    (hDim : Module.finrank ℝ E = 4)
    (B : E →L[ℝ] E →L[ℝ] ℝ) (p : Fin 4 → E)
    (hp : ∀ i j, B (p i) (p j) = if i = j then horizonLorentzFrameSign i else 0)
    (C : ℕ → E →L[ℝ] E →L[ℝ] ℝ)
    (q : ℕ → Fin 4 → E) (q₀ : Fin 4 → E)
    (hQ : ∀ i, Tendsto (fun n => q n i) atTop (𝓝 (q₀ i)))
    (L : ℕ → E ≃L[ℝ] E)
    (hN : Tendsto (fun n => ‖(L n).toContinuousLinearMap‖) atTop atTop)
    (hMetric : ∀ᶠ n in atTop,
      (∀ u v, C n u v = C n v u) ∧
      (∀ u v, C n (L n u) (L n v) = B u v) ∧
      (∀ i j, C n (q n i) (q n j) = if i = j then horizonLorentzFrameSign i else 0))
    (hFuture : ∀ᶠ n in atTop, 1 ≤ -C n (q n 0) (L n (p 0))) :
    let γ := fun n => -C n (q n 0) (L n (p 0))
    Tendsto γ atTop atTop := by
  obtain ⟨Q,hQpos,hQbound⟩ := horizon_eventually_bounded_convergent_frame q q₀ hQ
  let f : Fin 4 → E →L[ℝ] ℝ := fun j => (horizonLorentzFrameSign j) • B (p j)
  let D := 1 + ∑ j : Fin 4, ‖f j‖
  have hD : 0 < D := by dsimp [D]; positivity
  have hDB (j : Fin 4) : ‖f j‖ ≤ D := by
    have hh := Finset.single_le_sum (f:=fun i => ‖f i‖) (fun i _ => norm_nonneg _) (Finset.mem_univ j)
    dsimp [D]
    linarith only [hh]
  apply horizon_gamma_of_return_norm_escape (fun n => ‖(L n).toContinuousLinearMap‖)
    (fun n => -C n (q n 0) (L n (p 0))) hN (C:=16*Q*D) (by positivity) hFuture
  filter_upwards [hMetric,hQbound] with n hM hQB
  have h := horizon_lorentz_operator_norm_between_frames hDim B (C n) hM.1 p (q n)
    hp hM.2.2 (L n) hM.2.1 hD.le hQpos.le hDB hQB
  simpa only [abs_neg] using h

end
end EMClassification
#print axioms EMClassification.horizon_actual_return_gamma_escape

