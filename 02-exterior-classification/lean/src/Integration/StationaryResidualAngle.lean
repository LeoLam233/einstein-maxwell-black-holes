import integration_tod3.StationaryResidualTransport
import integration_tod3.StationaryPolynomialContinue

/-! The original local angle comparison and the denominator-cleared
continuation are distinct steps. The initial zero is assumed only
at one physical pullback at θ=0, not on a parameter interval. -/
namespace EMClassification.Tod3.StationaryTransform
open Filter Set
open scoped Topology Polynomial
noncomputable section

theorem actual_residual_zero_near_angle_origin
    (A B R M : ℝ→R4) (ε : ℝ) (ε0 : 0<ε)
    (inv : ∀ t∈Ioo (-ε) ε,B t*A t=1)
    (hB : ∀ t∈Ioo (-ε) ε,MatrixAngleDeriv B (-(M t*B t)) t)
    (hR : ∀ t∈Ioo (-ε) ε,MatrixAngleDeriv R ((M t).transpose*R t+R t*M t) t)
    (h0 : R 0=0) :
    ∀ᶠ t in 𝓝 (0:ℝ),R t=0 := by
  let U := Ioo (-ε) ε
  have hU : IsOpen U := isOpen_Ioo
  have h0u : (0:ℝ)∈U := ⟨neg_lt_zero.mpr ε0,ε0⟩
  have hv (t : ℝ) (ht : t∈U) :
      MatrixAngleDeriv (fun t=>(B t).transpose*R t*B t) 0 t :=
    actual_comoving_residual_derivative B R (M t) (-(M t*B t))
      ((M t).transpose*R t+R t*M t) t (hB t ht) (hR t ht) rfl rfl
  have hu : ∀ᶠ t in 𝓝 (0:ℝ),t∈U := hU.mem_nhds h0u
  filter_upwards [hu] with t ht
  apply actual_residual_zero_from_inverse_transport (A t) (B t) (R t) (inv t ht)
  ext i j
  let f := fun t : ℝ=>((B t).transpose*R t*B t) i j
  have hf : DifferentiableOn ℝ f U := fun t h=> (hv t h i j).differentiableAt.differentiableWithinAt
  have hd : U.EqOn (deriv f) 0 := fun t h=> (hv t h i j).deriv
  have hEq : f t=f 0 := hU.is_const_of_deriv_eq_zero
    (convex_Ioo (-ε) ε).isPreconnected hf hd ht h0u
  change f t=0
  rw [hEq]
  simp [f,h0]

theorem actual_stationary_residual_all_regular_parameters
    (A B R M : ℝ→R4) (ε : ℝ) (ε0 : 0<ε)
    (inv : ∀ t∈Ioo (-ε) ε,B t*A t=1)
    (hB : ∀ t∈Ioo (-ε) ε,MatrixAngleDeriv B (-(M t*B t)) t)
    (hR : ∀ t∈Ioo (-ε) ε,MatrixAngleDeriv R ((M t).transpose*R t+R t*M t) t)
    (h0 : R 0=0) (D : ℝ[X]) (D0 : D.eval 1≠0)
    (Q : ℝ→R4)
    (rat : ∀ i j,OverPolynomial D (fun s=>Q s i j))
    (read : ∀ᶠ t in 𝓝 (0:ℝ),Q (Real.cos t)=R t) :
    ∀ s,D.eval s≠0→Q s=0 := by
  have hz := actual_residual_zero_near_angle_origin A B R M ε ε0 inv hB hR h0
  intro s hs
  ext i j
  have hQ : ∀ᶠ t in 𝓝 (0:ℝ),Q (Real.cos t) i j=0 := by
    filter_upwards [read,hz] with t hrt hzt
    rw [hrt,hzt]
    rfl
  exact polynomial_angle_continuation D (fun s=>Q s i j) D0 (rat i j) hQ s hs

#print axioms actual_residual_zero_near_angle_origin
#print axioms actual_stationary_residual_all_regular_parameters
end
end EMClassification.Tod3.StationaryTransform

