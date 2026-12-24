import integration_tod3.SpinActualNativeImprovedConformal
import integration_tod3.SpinActualNativeParallelForcesFlat

/-! C30R Corollary rigidity's exact physical flatness conclusion:
the actual nonzero parallel limit for ∇⁺ on the original half
implies full Riemann flatness of the same written metric e^{2u}h. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actual_native_improved_parallel_gives_conformal_flat
    (h : SpatialCov2) (u : SpaceModel→ℝ) (H : ∀ a b,ContDiff ℝ ∞ (fun y=>h y a b))
    (U : ContDiff ℝ ∞ u)
    (sy : ∀ y a b,h y a b=h y b a)
    (po : ∀ y (v : Tangent),v≠0→0<spinPhysicalQuadratic (h y) v)
    (Ω : Set SpaceModel) (O : IsOpen Ω) (x : SpaceModel) (hx : x∈Ω)
    (q : SpaceModel→Spin) (Q : ∀ a,ContDiff ℝ ∞ (fun y=>q y a))
    (parallel : ∀ y∈Ω,∀ i,actualNativeSpinImprovedCov h u i q y=0)
    (nonzero : q x≠0) (i j : Ix3) :
    actualNativeOriginalRiemannMatrix (nativeSpinConformalMetric h (fun y=>Real.exp (u y))) i j x=0 := by
  let ℓ := fun y=>Real.exp (u y)
  let g := nativeSpinConformalMetric h ℓ
  let z := actualNativeSpinHalfConformal u q
  have hℓ : ContDiff ℝ ∞ ℓ := U.exp
  have G (a b : Ix3) : ContDiff ℝ ∞ (fun y=>g y a b) := (hℓ.pow 2).mul (H a b)
  have syg (y : SpaceModel) (a b : Ix3) : g y a b=g y b a := by
    change (ℓ y)^2*h y a b=(ℓ y)^2*h y b a
    rw [sy y a b]
  have pog (y : SpaceModel) := actual_native_spin_conformal_metric_positive (h y) (ℓ y)
    (Real.exp_pos (u y)) (po y)
  have M : ContDiff ℝ ∞ (fun y=>Real.exp (-u y/2)) := (U.neg.div_const 2).exp
  have Z (a : Fin 2) : ContDiff ℝ ∞ (fun y=>z y a) :=
    (Complex.ofRealCLM.contDiff.comp M).mul (Q a)
  have Nz : z x≠0 := by
    intro e
    change (Real.exp (-u x/2):ℂ) • q x=0 at e
    have cp : (Real.exp (-u x/2):ℂ)≠0 :=
      Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    exact nonzero ((smul_eq_zero.mp e).resolve_left cp)
  have P (y : SpaceModel) (hy : y∈Ω) (i : Ix3) : actualNativeSpinCov g i z y=0 := by
    change actualNativeSpinCov (nativeSpinConformalMetric h (fun y=>Real.exp (u y))) i
      (actualNativeSpinHalfConformal u q) y=0
    rw [actual_native_half_conformal_improved_connection h u H sy po y
      (U.differentiable (by simp) y) i q (fun a=>(Q a).differentiable (by simp) y),
      parallel y hy i,smul_zero]
  exact actual_native_parallel_spinor_forces_true_Riemann_zero g G syg pog Ω O x hx z Z P Nz i j

#print axioms actual_native_improved_parallel_gives_conformal_flat
end
end EMClassification.Tod3.SpinClifford
