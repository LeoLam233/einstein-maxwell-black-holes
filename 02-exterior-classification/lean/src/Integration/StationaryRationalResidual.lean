import integration_tod3.StationaryPolynomialContinue
import integration_tod3.StationaryStressConformal

/-! Polynomial-denominator certificate for the production
coordinate Ricci residual at a fixed spacetime point. Each term
uses the same g, the same inverse metric and the same Maxwell
tensor entries. Differentiated metric-family jet receipts are
the explicit remaining input, not a residual-vanishing axiom. -/
namespace EMClassification.Tod3.StationaryTransform
open Polynomial
open scoped BigOperators Polynomial
noncomputable section

theorem polynomialOver_const (D : ℝ[X]) (r : ℝ) : OverPolynomial D (fun _=>r) := by
  simpa only [Polynomial.eval_C] using polynomial_is_over D (Polynomial.C r)

theorem polynomialOver_congr_entry (D : ℝ[X]) {f g : ℝ→ℝ} (hf : OverPolynomial D f)
    (h : ∀ s,D.eval s≠0→f s=g s) : OverPolynomial D g := by
  obtain ⟨p,n,hp⟩ := hf
  exact ⟨p,n,fun s hs=>(h s hs).symm.trans (hp s hs)⟩

theorem polynomialOver_sum {ι : Type*} (D : ℝ[X]) (S : Finset ι) (f : ι→ℝ→ℝ)
    (hf : ∀ i∈S,OverPolynomial D (f i)) :
    OverPolynomial D (fun s=>∑ i∈S,f i s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using polynomialOver_const D 0
  | insert i S hi ih =>
    simpa only [Finset.sum_insert hi] using polynomialOver_add D
      (hf i (Finset.mem_insert_self _ _)) (ih (fun j hj=>hf j (Finset.mem_insert_of_mem hj)))

theorem actual_rational_Christoffel_slot
    (D : ℝ[X]) (g : ℝ→Cov2) (x : SpaceTimeModel)
    (inv : ∀ i j,OverPolynomial D (fun s=>((g s x)⁻¹) i j))
    (dg : ∀ d a b,OverPolynomial D (fun s=>chartPartial (fun y=>g s y a b) x d))
    (a i j : Ix4) :
    OverPolynomial D (fun s=>christoffel (g s) x a i j) := by
  unfold christoffel
  change OverPolynomial D (fun s=>(∑ b, ((g s x)⁻¹) a b *
      (chartPartial (fun y=>g s y b j) x i+chartPartial (fun y=>g s y b i) x j-
       chartPartial (fun y=>g s y i j) x b))/2)
  simp only [div_eq_mul_inv]
  exact polynomialOver_mul D (polynomialOver_sum D Finset.univ _ (fun b _=>
    polynomialOver_mul D (inv a b) (polynomialOver_sub D (polynomialOver_add D (dg i b j) (dg j b i))
      (dg b i j)))) (polynomialOver_const D ((2:ℝ)⁻¹))

theorem actual_rational_Ricci_slot
    (D : ℝ[X]) (g : ℝ→Cov2) (x : SpaceTimeModel)
    (Γ : ∀ a i j,OverPolynomial D (fun s=>christoffel (g s) x a i j))
    (dΓ : ∀ d a i j,OverPolynomial D (fun s=>chartPartial (fun y=>christoffel (g s) y a i j) x d))
    (i j : Ix4) :
    OverPolynomial D (fun s=>ricci (g s) x i j) := by
  unfold ricci
  exact polynomialOver_sum D Finset.univ _ (fun k _=>
    polynomialOver_add D (polynomialOver_sub D (dΓ k k i j) (dΓ j k i k))
      (polynomialOver_sum D Finset.univ _ (fun l _=>
        polynomialOver_sub D (polynomialOver_mul D (Γ k k l) (Γ l i j))
         (polynomialOver_mul D (Γ k j l) (Γ l i k)))))

theorem actual_rational_stress_slot
    (D : ℝ[X]) (g F : ℝ→Cov2) (x : SpaceTimeModel)
    (gg : ∀ i j,OverPolynomial D (fun s=>g s x i j))
    (inv : ∀ i j,OverPolynomial D (fun s=>((g s x)⁻¹) i j))
    (hF : ∀ i j,OverPolynomial D (fun s=>F s x i j))
    (i j : Ix4) :
    OverPolynomial D (fun s=>emStress (g s) (F s) x i j) := by
  have hR (a b : Ix4) : OverPolynomial D (fun s=>raiseTwo (g s) (F s) x a b) :=
    polynomialOver_sum D Finset.univ _ (fun u _=>polynomialOver_sum D Finset.univ _
      (fun v _=>polynomialOver_mul D (polynomialOver_mul D (inv a u) (inv b v)) (hF u v)))
  unfold emStress
  simp only [div_eq_mul_inv]
  exact polynomialOver_sub D (polynomialOver_sum D Finset.univ _ (fun a _=>
    polynomialOver_sum D Finset.univ _ (fun b _=>polynomialOver_mul D
      (polynomialOver_mul D (hF i a) (inv a b)) (hF j b))))
    (polynomialOver_mul D (polynomialOver_mul D (gg i j) (polynomialOver_const D ((4:ℝ)⁻¹)))
      (polynomialOver_sum D Finset.univ _ (fun a _=>polynomialOver_sum D Finset.univ _
        (fun b _=>polynomialOver_mul D (hF a b) (hR a b)))))

def continuedResidual (g F₁ H : ℝ→Cov2) (x : SpaceTimeModel) (i j : Ix4) (s : ℝ) : ℝ :=
  ricci (g s) x i j-2*(emStress (g s) (F₁ s) x i j+(1-s^2)*emStress (g s) (H s) x i j)

theorem continuedResidual_agrees_physical
    (g F₁ H : ℝ→Cov2) (x : SpaceTimeModel) (i j : Ix4) (s : ℝ) (hs : 0≤1-s^2) :
    continuedResidual g F₁ H x i j s =
      ricci (g s) x i j-2*(emStress (g s) (F₁ s) x i j+
        emStress (g s) (scaledPhysicalForm (Real.sqrt (1-s^2)) (H s)) x i j) := by
  rw [actual_emStress_square_root_rotation (g s) (H s) x s hs]
  rfl

theorem actual_rational_Ricci_residual
    (D : ℝ[X]) (g F₁ H : ℝ→Cov2) (x : SpaceTimeModel) (i j : Ix4)
    (hR : OverPolynomial D (fun s=>ricci (g s) x i j))
    (hF : OverPolynomial D (fun s=>emStress (g s) (F₁ s) x i j))
    (hH : OverPolynomial D (fun s=>emStress (g s) (H s) x i j)) :
    OverPolynomial D (continuedResidual g F₁ H x i j) := by
  have hp : OverPolynomial D (fun s=>1-s^2) := by
    refine polynomialOver_congr_entry D (polynomial_is_over D (1-Polynomial.X^2)) ?_
    intro s _
    simp only [Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_pow,Polynomial.eval_X]
  unfold continuedResidual
  exact polynomialOver_sub D hR (polynomialOver_mul D (polynomialOver_const D 2)
    (polynomialOver_add D hF (polynomialOver_mul D hp hH)))

#print axioms actual_rational_Christoffel_slot
#print axioms actual_rational_Ricci_slot
#print axioms actual_rational_stress_slot
#print axioms continuedResidual_agrees_physical
#print axioms actual_rational_Ricci_residual
end
end EMClassification.Tod3.StationaryTransform

