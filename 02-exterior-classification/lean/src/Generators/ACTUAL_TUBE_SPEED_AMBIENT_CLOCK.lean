import TOD6_HORIZON_GENERATOR_UNIFORM_TUBE_LOWER_DIFFERENTIAL_R2

namespace EMClassification

/-- The same coordinate differential gives the lifted speed bound
    needed in the one ambient terminal chart. -/
theorem horizon_actual_tube_speed_from_ambient_clock
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (J : E →L[ℝ] F) (v : E) (W : F) (hRead : W = J v)
    (c K τ' : ℝ) (hc : 0 < c)
    (hLower : c*‖v‖ ≤ ‖J v‖) (hCone : ‖W‖ ≤ K*τ') :
    ‖v‖ ≤ (K/c)*τ' := by
  have h := hLower.trans (hRead ▸ hCone)
  calc
    ‖v‖ ≤ (K*τ')/c := (le_div_iff₀ hc).mpr (by rwa [mul_comm ‖v‖ c])
    _ = (K/c)*τ' := by ring

end EMClassification
#print axioms EMClassification.horizon_actual_tube_speed_from_ambient_clock