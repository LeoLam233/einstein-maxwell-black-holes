import integration_tod3.StationaryActualAngleReferenceStress
import Mathlib.Analysis.Complex.Basic

/-! Read the real radial derivative of P₂-i b=U⁻¹-1 and the
complex derivative of C=Φ/U from the true original Ernst jets.
All derivatives here are ordinary real-parameter derivatives
of the same complex fields along the same written rays. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000

theorem actual_real_ray_complex_inverse_derivative
    (u : ℝ→ℂ) (x : ℝ) (d : ℂ) (U : HasDerivAt u d x)
    (D : DifferentiableAt ℝ (fun y=>(u y)⁻¹) x) (h : u x≠0) :
    deriv (fun y=>(u y)⁻¹) x= -d/(u x)^2 := by
  have E : (fun y=>u y*(u y)⁻¹)=ᶠ[𝓝 x](fun _=>1) :=
    (U.continuousAt.eventually ((isOpen_compl_singleton : IsOpen ({0}ᶜ : Set ℂ)).mem_nhds h)).mono
      (fun y hy=>mul_inv_cancel₀ hy)
  have W := (U.mul D.hasDerivAt).congr_of_eventuallyEq E.symm
  have Q := W.unique (hasDerivAt_const x (1:ℂ))
  change d*(u x)⁻¹+u x*deriv (fun y=>(u y)⁻¹) x=0 at Q
  field_simp [h] at Q ⊢
  linear_combination Q

theorem actual_outer_inverse_and_ratio_differentiate_same_germs
    {I : Type*} {l : Filter I} (r : I→ℝ) (U Φ : I→ℝ→ℂ)
    (u φ : I→ℂ) (β a b : ℂ)
    (diff : ∀ᶠ k in l,0<r k ∧ U k 0≠0 ∧
      HasDerivAt (U k) (u k) 0 ∧ HasDerivAt (Φ k) (φ k) 0 ∧
      DifferentiableAt ℝ (fun y=>(U k y)⁻¹) 0)
    (Uv : Tendsto (fun k=>(r k:ℂ)*U k 0) l (𝓝 1))
    (Φv : Tendsto (fun k=>(r k:ℂ)*Φ k 0) l (𝓝 β))
    (Ud : Tendsto (fun k=>(r k:ℂ)*u k) l (𝓝 a))
    (Φd : Tendsto (fun k=>(r k:ℂ)*φ k) l (𝓝 b)) :
    Tendsto (fun k=>deriv (fun t=>(U k t)⁻¹-1) 0/(r k:ℂ)) l (𝓝 (-a)) ∧
    Tendsto (fun k=>deriv (fun t=>Φ k t/U k t) 0) l (𝓝 (b-β*a)) := by
  have U2 : Tendsto (fun k=>((r k:ℂ)*U k 0)^2) l (𝓝 1) := by
    simpa only [one_pow] using Uv.pow 2
  have j := Ud.neg.div U2 one_ne_zero
  simp only [div_one] at j
  have q := (Φd.div Uv one_ne_zero).sub ((Φv.mul Ud).div U2 one_ne_zero)
  simp only [div_one] at q
  have read (k : I) (p : 0<r k ∧ U k 0≠0 ∧
      HasDerivAt (U k) (u k) 0 ∧ HasDerivAt (Φ k) (φ k) 0 ∧
      DifferentiableAt ℝ (fun y=>(U k y)⁻¹) 0) :
      deriv (fun t=>(U k t)⁻¹-1) 0= -(u k)/(U k 0)^2 ∧
      deriv (fun t=>Φ k t/U k t) 0=φ k*(U k 0)⁻¹-Φ k 0*u k/(U k 0)^2 := by
    have inv := actual_real_ray_complex_inverse_derivative (U k) 0 (u k) p.2.2.1 p.2.2.2.2 p.2.1
    have hi : HasDerivAt (fun t=>(U k t)⁻¹) (-(u k)/(U k 0)^2) 0 := inv ▸ p.2.2.2.2.hasDerivAt
    refine ⟨(hi.sub_const 1).deriv,?_⟩
    have H := (p.2.2.2.1.mul hi).deriv
    change deriv (fun t=>Φ k t*(U k t)⁻¹) 0=
      φ k*(U k 0)⁻¹+Φ k 0*(-u k/(U k 0)^2) at H
    simp only [div_eq_mul_inv]
    rw [H]
    ring
  constructor
  · apply j.congr'
    filter_upwards [diff] with k p
    change -((r k:ℂ)*u k)/((r k:ℂ)*U k 0)^2=_
    rw [(read k p).1]
    have S : (r k:ℂ)≠0 := Complex.ofReal_ne_zero.mpr p.1.ne'
    field_simp [S,p.2.1]
  · apply q.congr'
    filter_upwards [diff] with k p
    change (r k:ℂ)*φ k/((r k:ℂ)*U k 0)-
      ((r k:ℂ)*Φ k 0*((r k:ℂ)*u k))/((r k:ℂ)*U k 0)^2=_
    rw [(read k p).2]
    have S : (r k:ℂ)≠0 := Complex.ofReal_ne_zero.mpr p.1.ne'
    field_simp [S,p.2.1]

#print axioms actual_real_ray_complex_inverse_derivative
#print axioms actual_outer_inverse_and_ratio_differentiate_same_germs
end
end EMClassification.Tod3.SwitchedFlux