import integration_tod3.SpinActualWeakSmooth

/-! The actual coordinate divergence-form operator has the literal
cutoff product rule needed for C30R's Dirac annihilator. The
coefficient and all derivatives are the same local chart functions;
in particular, the commutator uses only first derivatives of the
test function. -/
namespace EMClassification.Tod3.SpinWeak
open Set Function SpinCompactness
open scoped ContDiff BigOperators
noncomputable section

theorem chartDirectional_add (v : CubePoint) {p q : CubePoint→ℝ}
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (x : CubePoint) :
    chartDirectional v (fun y=>p y+q y) x =
      chartDirectional v p x+chartDirectional v q x := by
  change fderiv ℝ (p+q) x v=_
  rw [fderiv_add (hp.differentiable (by simp) x) (hq.differentiable (by simp) x)]
  rfl

def chartDivergenceScalar (A : Fin 3→Fin 3→CubePoint→ℝ)
    (p : CubePoint→ℝ) (x : CubePoint) : ℝ :=
  ∑ i,∑ j,chartDirectional (cubeCoordinate i)
    (fun y=>A i j y*chartDirectional (cubeCoordinate j) p y) x

def chartDivergenceCross (A : Fin 3→Fin 3→CubePoint→ℝ)
    (χ p : CubePoint→ℝ) (x : CubePoint) : ℝ :=
  ∑ i,∑ j,(chartDirectional (cubeCoordinate i) χ x*
      (A i j x*chartDirectional (cubeCoordinate j) p x)+
    chartDirectional (cubeCoordinate i) p x*
      (A i j x*chartDirectional (cubeCoordinate j) χ x))

set_option maxHeartbeats 1400000 in
theorem actual_chart_divergence_cutoff_product
    (A : Fin 3→Fin 3→CubePoint→ℝ) (χ p : CubePoint→ℝ)
    (hA : ∀ i j,ContDiff ℝ ∞ (A i j)) (hχ : ContDiff ℝ ∞ χ) (hp : ContDiff ℝ ∞ p)
    (x : CubePoint) :
    chartDivergenceScalar A (fun y=>χ y*p y) x =
      χ x*chartDivergenceScalar A p x+p x*chartDivergenceScalar A χ x+
      chartDivergenceCross A χ p x := by
  let δ := fun i=>chartDirectional (cubeCoordinate i)
  have d (f : CubePoint→ℝ) (F : ContDiff ℝ ∞ f) (j : Fin 3) : ContDiff ℝ ∞ (δ j f) :=
    smooth_chartDirectional F _
  have all (i j : Fin 3) : δ i (fun y=>A i j y*δ j (fun z=>χ z*p z) y) x =
      χ x*δ i (fun y=>A i j y*δ j p y) x+p x*δ i (fun y=>A i j y*δ j χ y) x+
        (δ i χ x*(A i j x*δ j p x)+δ i p x*(A i j x*δ j χ x)) := by
    let a := fun y=>A i j y*δ j p y
    let b := fun y=>A i j y*δ j χ y
    have aC : ContDiff ℝ ∞ a := (hA i j).mul (d p hp j)
    have bC : ContDiff ℝ ∞ b := (hA i j).mul (d χ hχ j)
    have e : (fun y=>A i j y*δ j (fun z=>χ z*p z) y) = fun y=>χ y*a y+p y*b y := by
      funext y
      change A i j y*chartDirectional (cubeCoordinate j) (fun z=>χ z*p z) y=_
      rw [chartDirectional_mul (cubeCoordinate j) hχ hp]
      simp only [a,b,δ]
      ring
    rw [e]
    change chartDirectional (cubeCoordinate i) (fun y=>χ y*a y+p y*b y) x=_
    rw [chartDirectional_add (cubeCoordinate i) (hχ.mul aC) (hp.mul bC),
      chartDirectional_mul (cubeCoordinate i) hχ aC,chartDirectional_mul (cubeCoordinate i) hp bC]
    change _=χ x*chartDirectional (cubeCoordinate i) a x+p x*chartDirectional (cubeCoordinate i) b x+
      (chartDirectional (cubeCoordinate i) χ x*a x+chartDirectional (cubeCoordinate i) p x*b x)
    ring
  calc
    chartDivergenceScalar A (fun y=>χ y*p y) x =
        ∑ i,∑ j,(χ x*δ i (fun y=>A i j y*δ j p y) x+p x*δ i (fun y=>A i j y*δ j χ y) x+
          (δ i χ x*(A i j x*δ j p x)+δ i p x*(A i j x*δ j χ x))) :=
      Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>all i j))
    _ = _ := by
      simp only [Finset.sum_add_distrib,←Finset.mul_sum,chartDivergenceScalar,chartDivergenceCross,δ]

#print axioms actual_chart_divergence_cutoff_product
end
end EMClassification.Tod3.SpinWeak
