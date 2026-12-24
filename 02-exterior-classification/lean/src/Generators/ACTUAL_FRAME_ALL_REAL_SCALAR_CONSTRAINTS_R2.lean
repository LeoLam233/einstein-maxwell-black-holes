import TOD6_HORIZON_GENERATOR_ACTUAL_FRAME_PHYSICAL_PERP_SCALAR

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

/-- The actual globally defined scalar constraints may be propagated
without a single chart covering the full generator. -/
theorem horizon_frame_all_real_scalar_from_local_jet
    (u : ℝ → ℝ) (h : ∀ t, HasDerivAt u 0 t) :
    ∀ t, u t = u 0 := by
  intro t
  by_cases ht : 0 ≤ t
  · exact horizon_generator_scalar_constant_from_zero_deriv u 0 t ht (fun s _ => h s)
  · exact (horizon_generator_scalar_constant_from_zero_deriv u t 0 (le_of_not_ge ht)
      (fun s _ => h s)).symm

theorem horizon_frame_all_real_perp_from_local_jet
    (u κ P : ℝ → ℝ) (hP : ∀ t, HasDerivAt P (κ t) t)
    (hu : ∀ t, HasDerivAt u (κ t*u t) t) (h0 : u 0 = 0) :
    ∀ t, u t = 0 := by
  let v := fun t => Real.exp (-P t) * u t
  have hV (t : ℝ) : HasDerivAt v 0 t := by
    have hx := (Real.hasDerivAt_exp (-P t)).comp t (hP t).neg
    have hv := hx.mul (hu t)
    change HasDerivAt v (Real.exp (-P t) * -κ t * u t + Real.exp (-P t) * (κ t * u t)) t at hv
    exact hv.congr_deriv (by ring)
  intro t
  have h := horizon_frame_all_real_scalar_from_local_jet v hV t
  have h' : Real.exp (-P t) * u t = 0 := by simpa only [v,h0,mul_zero] using h
  exact (mul_eq_zero.mp h').resolve_left (Real.exp_ne_zero _)

end
end EMClassification
#print axioms EMClassification.horizon_frame_all_real_scalar_from_local_jet
#print axioms EMClassification.horizon_frame_all_real_perp_from_local_jet