import EINSTEIN_MAXWELL
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace EMClassification
noncomputable section

/-- The trace of the actual Levi-Civita connection is one half of the
inverse-metric trace of the directional metric derivative. The two
coordinate derivative slots not differentiating in direction j cancel
by the symmetry of the inverse metric, with all four slots explicit. -/
theorem chartGamma_trace_metric (g : Cov2) (x : SpaceTimeModel) (j : Ix4)
    (hsym : ∀ i b, ((g x)⁻¹) i b = ((g x)⁻¹) b i) :
    (∑ i, christoffel g x i i j) =
      (∑ i, ∑ b, ((g x)⁻¹) i b * chartPartial (fun y => g y b i) x j)/2 := by
  let A := (g x)⁻¹
  let L (i b : Ix4) := A i b * chartPartial (fun y => g y b j) x i
  let C (i b : Ix4) := A i b * chartPartial (fun y => g y b i) x j
  let R (i b : Ix4) := A i b * chartPartial (fun y => g y i j) x b
  have hswap : (∑ i, ∑ b, L i b) = ∑ i, ∑ b, R i b := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro b _
    simp only [L,R,A,hsym b i]
  have hrow (i : Ix4) : christoffel g x i i j = (∑ b, (L i b + C i b - R i b))/2 := by
    unfold christoffel
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    dsimp only [A,L,C,R]
    ring
  simp_rw [hrow, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hswap]
  change ((∑ i, ∑ b, R i b) + (∑ i, ∑ b, C i b) - (∑ i, ∑ b, R i b))/2 =
    (∑ i, ∑ b, C i b)/2
  ring

end
end EMClassification

#print axioms EMClassification.chartGamma_trace_metric
