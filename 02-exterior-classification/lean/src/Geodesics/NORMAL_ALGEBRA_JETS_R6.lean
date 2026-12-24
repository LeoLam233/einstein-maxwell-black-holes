import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

open Set Filter
open scoped BigOperators

namespace EMClassification

variable {P E F : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- In the actual geodesic system the Christoffel acceleration is quadratic
in velocity. Dependence on the base point does not contribute to its
linearization at the zero section. -/
theorem actualQuadraticAcceleration_hasFDerivAt_zero
    (B : P → E →L[ℝ] E →L[ℝ] F) (p : P)
    (hB : DifferentiableAt ℝ B p) :
    HasFDerivAt (fun z : P × E => B z.1 z.2 z.2)
      (0 : (P × E) →L[ℝ] F) (p,0) := by
  have hf := (ContinuousLinearMap.fst ℝ P E).hasFDerivAt (x := (p,(0:E)))
  have hs := (ContinuousLinearMap.snd ℝ P E).hasFDerivAt (x := (p,(0:E)))
  have hbase : HasFDerivAt B (fderiv ℝ B p)
      ((ContinuousLinearMap.fst ℝ P E) (p,(0:E))) := hB.hasFDerivAt
  have hcoeff := HasFDerivAt.comp
    (f := fun z : P × E => z.1) (f' := ContinuousLinearMap.fst ℝ P E)
    (g := B) (g' := fderiv ℝ B p) (p,(0:E)) hbase hf
  have happly := (hcoeff.clm_apply hs).clm_apply hs
  have hs0 : (ContinuousLinearMap.snd ℝ P E) (p,(0:E)) = 0 := rfl
  rw [hs0] at happly
  have hflip (Q : (P × E) →L[ℝ] E →L[ℝ] F) : Q.flip 0 = 0 := by
    apply ContinuousLinearMap.ext
    intro w
    change Q w 0 = 0
    exact map_zero _
  simpa [hflip] using happly

/-- The state linearization has nilpotent off-diagonal velocity block.
No completeness of the physical flow is used. -/
theorem actualQuadraticGeodesicState_hasFDerivAt_zero
    (B : E → E →L[ℝ] E →L[ℝ] E) (p : E)
    (hB : DifferentiableAt ℝ B p) :
    HasFDerivAt (fun z : E × E => (z.2, B z.1 z.2 z.2))
      ((ContinuousLinearMap.snd ℝ E E).prod (0 : (E × E) →L[ℝ] E)) (p,0) := by
  exact (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.prodMk
    (actualQuadraticAcceleration_hasFDerivAt_zero B p hB)

end EMClassification

namespace EMClassification

variable {I : Type*}

/-- The three written metric derivatives of the actual Christoffel
expression, before contraction with the inverse metric. -/
def actualChristoffelNumerator (D : I → I → I → ℝ) (r i j : I) : ℝ :=
  D i r j + D j r i - D r i j

/-- Exact lowering of the upper Christoffel slot in any nondegenerate
written metric chart. The first premise is the actual matrix inverse
identity, not a connection compatibility axiom. -/
theorem actualChristoffel_lower [Fintype I] [DecidableEq I] (g inv : I → I → ℝ) (D : I → I → I → ℝ)
    (hInv : ∀ r b, (∑ a, g r a * inv a b) = if r = b then 1 else 0)
    (r i j : I) :
    (∑ a, g r a * ((∑ b, inv a b * actualChristoffelNumerator D b i j)/2)) =
      actualChristoffelNumerator D r i j / 2 := by
  calc
    _ = (∑ a, ∑ b, g r a * inv a b * actualChristoffelNumerator D b i j) / 2 := by
      simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    _ = (∑ b, (∑ a, g r a * inv a b) * actualChristoffelNumerator D b i j) / 2 := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by
      simp_rw [hInv, ite_mul, one_mul, zero_mul]
      simp

/-- Compatibility in the three actual written slots, after
lowering the Christoffels. Only symmetry in the metric indices
is used; no commuting of arbitrary derivative slots is assumed. -/
theorem actualChristoffel_lower_metric_compatibility (D : I → I → I → ℝ)
    (hD : ∀ k i j, D k i j = D k j i) (k i j : I) :
    actualChristoffelNumerator D j k i / 2 +
      actualChristoffelNumerator D i k j / 2 = D k i j := by
  unfold actualChristoffelNumerator
  rw [hD k j i, hD i j k, hD j i k]
  ring

end EMClassification

namespace EMClassification

/-- Scalar integration at the end of the actual two-parameter Gauss
calculation. Continuity at the closed ends is enough. -/
theorem actualNormalGauss_scalarEndpoint (pairing : ℝ → ℝ) (q : ℝ)
    (hc : ContinuousOn pairing (Icc (0 : ℝ) 1))
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt pairing q t)
    (hzero : pairing 0 = 0) : pairing 1 = q := by
  obtain ⟨t,ht,h⟩ := exists_deriv_eq_slope pairing zero_lt_one hc
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
  rw [(hd t ht).deriv] at h
  simpa [hzero] using h.symm

/-- For each radius the differentiated energy can be read at the common
initial point, since it is the same scalar germ of the same variation. -/
theorem actualNormalGauss_energyJet (energy : ℝ → ℝ → ℝ) (t dq : ℝ)
    (hsame : energy t =ᶠ[nhds (0 : ℝ)] energy 0)
    (hd : HasDerivAt (energy 0) dq 0) : HasDerivAt (energy t) dq 0 :=
  hd.congr_of_eventuallyEq hsame

end EMClassification

#print axioms EMClassification.actualQuadraticAcceleration_hasFDerivAt_zero
#print axioms EMClassification.actualQuadraticGeodesicState_hasFDerivAt_zero
#print axioms EMClassification.actualChristoffel_lower
#print axioms EMClassification.actualChristoffel_lower_metric_compatibility
#print axioms EMClassification.actualNormalGauss_scalarEndpoint
#print axioms EMClassification.actualNormalGauss_energyJet
