import CAUSAL_ACTUAL_FROZEN_CONE_INCREMENTS
import TOD6_HORIZON_GENERATOR_FINITE_SCREEN_DISPLACEMENT

open Set Filter
open scoped Topology
namespace EMClassification
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At the terminal parameter, a real time coordinate from a single
physical ambient cone chart supplies the finite-length control. This
does not require the timelike path speed to extend continuously to
that terminal parameter. -/
theorem horizon_generator_inverse_speed_to_actual_increments
    (ψ dψ : ℝ → E) (τ dτ : ℝ → ℝ) {a b C : ℝ} (hab : a < b) (hC : 0 ≤ C)
    (hψ : ContinuousOn ψ (Icc a b)) (hτ : ContinuousOn τ (Icc a b))
    (hdψ : ∀ t ∈ Ioo a b, HasDerivAt ψ (dψ t) t)
    (hdτ : ∀ t ∈ Ioo a b, HasDerivAt τ (dτ t) t)
    (hSpeed : ∀ t ∈ Ioo a b, 0 ≤ dτ t ∧ ‖dψ t‖ ≤ C * dτ t) :
    dist (ψ b) (ψ a) ≤ C * (τ b-τ a) := by
  let T := ContinuousLinearMap.fst ℝ ℝ E
  let S := ContinuousLinearMap.snd ℝ ℝ E
  let f := fun t => (τ t,ψ t)
  let f' := fun t => (dτ t,dψ t)
  have hc : ContinuousOn f (Icc a b) := hτ.prodMk hψ
  have hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t := fun t ht => (hdτ t ht).prodMk (hdψ t ht)
  have hN : ∀ t ∈ Ioo a b, f' t ∈ actualFrozenCausalCone T S C := hSpeed
  have h := actualFrozenCausalCone_mem_increment T S f f' hab hC hc hd hN
  rw [dist_eq_norm]
  exact h.2
end EMClassification
#print axioms EMClassification.horizon_generator_inverse_speed_to_actual_increments