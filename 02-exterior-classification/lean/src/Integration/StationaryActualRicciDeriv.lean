import integration_tod3.StationaryRicciCovDerivative
import EINSTEIN_MAXWELL
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Taking the actual scalar angle derivative of the production
coordinate Ricci function. The input J and its space jet are tied to
the same Christoffel family by HasDerivAt, not independent tensors. -/
namespace EMClassification.Tod3.StationaryRicci
open scoped BigOperators
noncomputable section

theorem actual_angle_derivative_ricci
    (g : ℝ→Cov2) (x : SpaceTimeModel) (θ : ℝ) (J : Conn) (DJ : ConnJet) (b c : I)
    (hΓ : ∀ a i j,HasDerivAt (fun t=>christoffel (g t) x a i j) (J a i j) θ)
    (hDΓ : ∀ d a i j,HasDerivAt
      (fun t=>chartPartial (fun y=>christoffel (g t) y a i j) x d) (DJ d a i j) θ) :
    HasDerivAt (fun t=>ricci (g t) x b c)
      (coordinateRicciJet (fun a i j=>christoffel (g θ) x a i j) J DJ b c) θ := by
  let Γ (t : ℝ) (a i j : I) := christoffel (g t) x a i j
  have hp (i a : I) : HasDerivAt (fun t=>Γ t i i a*Γ t a b c-Γ t i c a*Γ t a b i)
    (J i i a*Γ θ a b c+Γ θ i i a*J a b c-J i c a*Γ θ a b i-Γ θ i c a*J a b i) θ := by
      convert ((hΓ i i a).mul (hΓ a b c)).sub ((hΓ i c a).mul (hΓ a b i)) using 1; ring
  have hsum (i : I) : HasDerivAt (fun t=>∑ a,(Γ t i i a*Γ t a b c-Γ t i c a*Γ t a b i))
    (∑ a,(J i i a*Γ θ a b c+Γ θ i i a*J a b c-
          J i c a*Γ θ a b i-Γ θ i c a*J a b i)) θ := by
    exact HasDerivAt.fun_sum (fun a _=>hp i a)
  have hi (i : I) : HasDerivAt
      (fun t=>chartPartial (fun y=>christoffel (g t) y i b c) x i-
      chartPartial (fun y=>christoffel (g t) y i b i) x c+
        ∑ a,(Γ t i i a*Γ t a b c-Γ t i c a*Γ t a b i))
      (DJ i i b c-DJ c i b i+
        ∑ a,(J i i a*Γ θ a b c+Γ θ i i a*J a b c-
          J i c a*Γ θ a b i-Γ θ i c a*J a b i)) θ :=
    ((hDΓ i i b c).sub (hDΓ c i b i)).add (hsum i)
  exact HasDerivAt.fun_sum (fun i _=>hi i)

theorem actual_angle_derivative_ricci_covariant
    (g : ℝ→Cov2) (x : SpaceTimeModel) (θ : ℝ) (J : Conn) (DJ : ConnJet) (b c : I)
    (sG : ∀ i j k,christoffel (g θ) x i j k=christoffel (g θ) x i k j)
    (sJ : ∀ i j k,J i j k=J i k j)
    (hΓ : ∀ a i j,HasDerivAt (fun t=>christoffel (g t) x a i j) (J a i j) θ)
    (hDΓ : ∀ d a i j,HasDerivAt
      (fun t=>chartPartial (fun y=>christoffel (g t) y a i j) x d) (DJ d a i j) θ) :
    HasDerivAt (fun t=>ricci (g t) x b c)
      (∑ i,(covDConnection (fun a p q=>christoffel (g θ) x a p q) J DJ i i b c-
        covDConnection (fun a p q=>christoffel (g θ) x a p q) J DJ c i b i)) θ := by
  rw [←actual_ricciJet_covariant _ J DJ b c sG sJ]
  exact actual_angle_derivative_ricci g x θ J DJ b c hΓ hDΓ

#print axioms actual_angle_derivative_ricci
#print axioms actual_angle_derivative_ricci_covariant
end
end EMClassification.Tod3.StationaryRicci

