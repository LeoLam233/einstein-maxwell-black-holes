import integration_tod3.PairedFluxActualMovingAngularErnst

/-! Differentiate the actual inverse and ratio in a real coordinate germ,
then take the moving angular limit. This reads the paper's actual
P₂−i b and C, not independent small potential fields. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000

theorem actual_outer_real_germ_derivatives_of_reciprocal_ratio
    (U Φ : ℝ→ℂ) (u φ : ℂ)
    (U₀ : U 0≠0) (Ud : HasDerivAt U u 0) (Φd : HasDerivAt Φ φ 0)
    (Id : DifferentiableAt ℝ (fun y=>(U y)⁻¹) 0) :
    deriv (fun t=>(U t)⁻¹-1) 0= -u/(U 0)^2 ∧
    deriv (fun t=>Φ t/U t) 0=φ*(U 0)⁻¹-Φ 0*u/(U 0)^2 := by
  have inv := actual_real_ray_complex_inverse_derivative U 0 u Ud Id U₀
  have hi : HasDerivAt (fun t=>(U t)⁻¹) (-u/(U 0)^2) 0 := inv ▸ Id.hasDerivAt
  refine ⟨(hi.sub_const 1).deriv,?_⟩
  have H := (Φd.mul hi).deriv
  change deriv (fun t=>Φ t*(U t)⁻¹) 0=φ*(U 0)⁻¹+Φ 0*(-u/(U 0)^2) at H
  simp only [div_eq_mul_inv]
  rw [H]
  ring

theorem actual_outer_moving_germ_supplies_first_reciprocal_ratio_rows
    {X : Type*} {l : Filter X} (r : X→ℝ) (U Φ : X→ℝ→ℂ) (u φ ω : X→ℂ) (β : ℂ) (C : ℝ)
    (diff : ∀ᶠ k in l,0<r k ∧ U k 0≠0 ∧
      HasDerivAt (U k) (u k) 0 ∧ HasDerivAt (Φ k) (φ k) 0 ∧
      DifferentiableAt ℝ (fun y=>(U k y)⁻¹) 0)
    (Uv : Tendsto (fun k=>(r k:ℂ)*U k 0) l (𝓝 1))
    (Φv : Tendsto (fun k=>(r k:ℂ)*Φ k 0) l (𝓝 β))
    (Ud : Tendsto (fun k=>(r k:ℂ)^2*u k+ω k) l (𝓝 0))
    (Φd : Tendsto (fun k=>(r k:ℂ)^2*φ k+β*ω k) l (𝓝 0))
    (w : ∀ᶠ k in l,‖ω k‖≤C) :
    Tendsto (fun k=>deriv (fun t=>(U k t)⁻¹-1) 0-ω k) l (𝓝 0) ∧
    Tendsto (fun k=>(r k:ℂ)*deriv (fun t=>Φ k t/U k t) 0) l (𝓝 0) := by
  obtain ⟨P,Q⟩ := actual_outer_moving_angular_same_reciprocal_and_ratio
    (fun k=>(r k:ℂ)*U k 0) (fun k=>(r k:ℂ)*Φ k 0) (fun k=>(r k:ℂ)^2*u k)
    (fun k=>(r k:ℂ)^2*φ k) ω β C Uv Φv Ud Φd w
  constructor
  · apply P.congr'
    filter_upwards [diff] with k d
    have R := (actual_outer_real_germ_derivatives_of_reciprocal_ratio (U k) (Φ k) (u k) (φ k)
      d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2).1
    rw [R]
    field_simp [Complex.ofReal_ne_zero.mpr d.1.ne',d.2.1]
  · apply Q.congr'
    filter_upwards [diff] with k d
    have R := (actual_outer_real_germ_derivatives_of_reciprocal_ratio (U k) (Φ k) (u k) (φ k)
      d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2).2
    rw [R]
    field_simp [Complex.ofReal_ne_zero.mpr d.1.ne',d.2.1]
 
#print axioms actual_outer_real_germ_derivatives_of_reciprocal_ratio
#print axioms actual_outer_moving_germ_supplies_first_reciprocal_ratio_rows
end
end EMClassification.Tod3.SwitchedFlux