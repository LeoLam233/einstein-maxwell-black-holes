import integration_tod3.StationaryActualRicciDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Actual chart variation of the Levi-Civita coefficients. The
covariant derivative of h=dot g appears with the original sign and
factor 1/2; no coordinate inverse derivative is silently dropped. -/
namespace EMClassification.Tod3.StationaryRicci
open scoped BigOperators
noncomputable section

def covDMetricPerturbation (Γ : Conn) (h : Cov₂) (dh : I→Cov₂) (d a b : I) : ℝ :=
  dh d a b-(∑ u, (Γ u d a*h u b+Γ u d b*h a u))

def lowerLinearLeviCivita (dh : I→Cov₂) (a b c : I) : ℝ :=
  (dh b a c+dh c a b-dh a b c)/2

def covariantLeviCivitaJet (G : Cov₂) (Γ : Conn) (h : Cov₂) (dh : I→Cov₂) (i b c : I) : ℝ :=
  ∑ a,G i a*lowerLinearLeviCivita (covDMetricPerturbation Γ h dh) a b c

theorem actual_lower_leviCivita_covariant
    (Γ : Conn) (h : Cov₂) (dh : I→Cov₂) (a b c : I)
    (torsion : ∀ u i j,Γ u i j=Γ u j i) (symm : ∀ i j,h i j=h j i) :
    lowerLinearLeviCivita (covDMetricPerturbation Γ h dh) a b c =
      lowerLinearLeviCivita dh a b c-(∑ u, Γ u b c*h a u) := by
  have eq (u : I) :
      (Γ u b a*h u c+Γ u b c*h a u)+(Γ u c a*h u b+Γ u c b*h a u)-
        (Γ u a b*h u c+Γ u a c*h b u)=2*(Γ u b c*h a u) := by
    rw [torsion u a b,torsion u a c,torsion u c b,symm b u]
    ring
  unfold lowerLinearLeviCivita covDMetricPerturbation
  have E := congrArg (fun q : I→ℝ=>∑ u,q u) (funext eq)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum] at E
  simp only [Finset.sum_add_distrib]
  linear_combination -E/2

theorem actual_leviCivita_connection_derivative
    (g : ℝ→Cov2) (x : SpaceTimeModel) (θ : ℝ)
    (Gdot : Cov₂) (dgdot : I→Cov₂)
    (hInv : ∀ i a,HasDerivAt (fun t=>((g t x)⁻¹) i a) (Gdot i a) θ)
    (hD : ∀ d a b,HasDerivAt (fun t=>chartPartial (fun y=>g t y a b) x d) (dgdot d a b) θ)
    (i b c : I) :
    HasDerivAt (fun t=>christoffel (g t) x i b c)
      (∑ a,(Gdot i a*lowerLinearLeviCivita (fun d p q=>chartPartial (fun y=>g θ y p q) x d) a b c+
        ((g θ x)⁻¹) i a*lowerLinearLeviCivita dgdot a b c)) θ := by
  let dg (t : ℝ) (d p q : I) := chartPartial (fun y=>g t y p q) x d
  have hd (a : I) : HasDerivAt
      (fun t=>dg t b a c+dg t c a b-dg t a b c) (dgdot b a c+dgdot c a b-dgdot a b c) θ :=
    ((hD b a c).add (hD c a b)).sub (hD a b c)
  have hi (a : I) : HasDerivAt
      (fun t=>((g t x)⁻¹) i a*(dg t b a c+dg t c a b-dg t a b c))
      (Gdot i a*(dg θ b a c+dg θ c a b-dg θ a b c)+
        ((g θ x)⁻¹) i a*(dgdot b a c+dgdot c a b-dgdot a b c)) θ :=
    (hInv i a).mul (hd a)
  have h0 := HasDerivAt.fun_sum (fun a (_ : a∈Finset.univ)=>hi a)
  have h1 := h0.div_const 2
  change HasDerivAt (fun t=>christoffel (g t) x i b c) _ θ at h1
  convert h1 using 1
  unfold lowerLinearLeviCivita
  rw [←tod_sum_div]
  apply Finset.sum_congr rfl; intro a _
  ring

theorem actual_inverse_LeviCivita_contraction
    (G Gdot h : Cov₂) (dG dh : I→Cov₂) (Γ : Conn) (i b c : I)
    (torsion : ∀ u i j,Γ u i j=Γ u j i) (symm : ∀ i j,h i j=h j i)
    (invDiff : ∀ i a,Gdot i a= -(∑ k,∑ u,G i k*h k u*G u a))
    (gammaRead : ∀ j b c,Γ j b c=∑ a,G j a*lowerLinearLeviCivita dG a b c) :
    (∑ a,(Gdot i a*lowerLinearLeviCivita dG a b c+G i a*lowerLinearLeviCivita dh a b c)) =
      covariantLeviCivitaJet G Γ h dh i b c := by
  let L (a : I) := lowerLinearLeviCivita dG a b c
  have hG : (∑ a,Gdot i a*L a)= -(∑ a,G i a*(∑ u,Γ u b c*h a u)) := calc
    _ = -(∑ a,∑ k,∑ u,G i k*h k u*G u a*L a) := by
      simp only [invDiff,neg_mul,Finset.sum_neg_distrib,Finset.sum_mul]
    _ = -(∑ k,∑ u,∑ a,G i k*h k u*G u a*L a) := by
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k _
      exact Finset.sum_comm
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl; intro k _
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro u _
      simp only [gammaRead,Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a _
      unfold L
      ring
  unfold covariantLeviCivitaJet
  simp only [actual_lower_leviCivita_covariant Γ h dh _ b c torsion symm,mul_sub,
    Finset.sum_sub_distrib,Finset.sum_add_distrib]
  change (∑ a,Gdot i a*L a)+_ = _
  rw [hG]
  ring

#print axioms actual_lower_leviCivita_covariant
#print axioms actual_leviCivita_connection_derivative
#print axioms actual_inverse_LeviCivita_contraction
end
end EMClassification.Tod3.StationaryRicci

