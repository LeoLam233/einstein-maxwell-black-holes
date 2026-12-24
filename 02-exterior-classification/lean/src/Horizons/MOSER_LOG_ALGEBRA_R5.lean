import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open Set
namespace EMClassification
noncomputable section

/-- Source logarithmic test: the drift coefficient remains in the
flux. This is the exact algebra needed after dividing the weak
nonnegative test by v+τ. -/
theorem horizon_log_test_flux_identity {ι : Type*} [Fintype ι]
    (a b c Dv Dψ : ι → ℝ) (v τ ψ d : ℝ)
    (hn : v + τ ≠ 0) :
    let u := v+τ
    let Dz := fun i : ι => -(Dv i)/u
    let _J := fun i : ι => -b i*v/u
    let P := fun i : ι => -(a i + b i*v)/u
    (∑ i, (a i + b i*v) * (Dψ i/u - ψ * Dv i/u^2)) +
        ((∑ i, c i*Dv i) + d*v) * (ψ/u) =
      -(∑ i, P i*Dψ i) -
        ψ * ((∑ i, (P i+c i)*Dz i) - d*v/u) := by
  dsimp only
  have h (i : ι) : (a i + b i*v) * (Dψ i/(v+τ) - ψ * Dv i/(v+τ)^2) +
      (c i*Dv i)*(ψ/(v+τ)) =
      - (-(a i+b i*v)/(v+τ))*Dψ i -
        ψ * ((-(a i+b i*v)/(v+τ)+c i)*(-(Dv i)/(v+τ))) := by
    field_simp
    ring
  have hSum := congrArg (fun a : ι → ℝ => ∑ i, a i) (funext h)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.sum_mul,← Finset.mul_sum] at hSum
  have hNeg : (∑ i : ι, -(-(a i+b i*v)/(v+τ))*Dψ i) =
      -(∑ i : ι, (-(a i+b i*v)/(v+τ))*Dψ i) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hNeg] at hSum
  rw [add_mul,← add_assoc,hSum,mul_sub]
  ring

end
end EMClassification
#print axioms EMClassification.horizon_log_test_flux_identity
