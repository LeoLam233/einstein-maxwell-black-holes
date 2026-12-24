import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.Deriv.Mul
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem other_end_actual_escaping_curve_squared_radius_second_derivative
    (x v : ℝ → V) (a : V) (t : ℝ)
    (hV : ∀ᶠ s in 𝓝 t, HasDerivAt x (v s) s)
    (hA : HasDerivAt v a t) :
    deriv (deriv (fun s => ‖x s‖^2)) t =
      2 * (‖v t‖^2 + inner ℝ (x t) a) := by
  let R := fun s : ℝ => ‖x s‖^2
  let G := fun s : ℝ => 2 * inner ℝ (x s) (v s)
  have hEq : deriv R =ᶠ[𝓝 t] G := by
    filter_upwards [hV] with s hs
    exact hs.norm_sq.deriv
  have h := ((HasDerivAt.inner ℝ hV.self_of_nhds hA).const_mul 2).deriv
  change deriv G t = _ at h
  change deriv (deriv R) t = _
  rw [hEq.deriv_eq,h,real_inner_self_eq_norm_sq]
  ring

theorem other_end_actual_escape_radial_acceleration_lower
    (x v : ℝ → V) (a : V) (t : ℝ)
    (hV : ∀ᶠ s in 𝓝 t, HasDerivAt x (v s) s)
    (hA : HasDerivAt v a t)
    (hSpeed : 3/4 ≤ ‖v t‖^2) (hSmall : ‖x t‖ * ‖a‖ ≤ 1/4) :
    1 ≤ deriv (deriv (fun s => ‖x s‖^2)) t := by
  rw [other_end_actual_escaping_curve_squared_radius_second_derivative x v a t hV hA]
  have h := (abs_real_inner_le_norm (x t) a).trans hSmall
  linarith [(abs_le.mp h).1]

end
end EMClassification
#print axioms EMClassification.other_end_actual_escaping_curve_squared_radius_second_derivative
#print axioms EMClassification.other_end_actual_escape_radial_acceleration_lower

