import integration_tod3.PairedFluxTracefree
import Mathlib.Analysis.Real.Sqrt

/-! C30R L4700–4712: the vector form of the four genuine weighted
Cauchy contributions. Works also if any individual geometric row
or the total vector vanishes. -/
namespace EMClassification.Tod3.PairedGeometry

open scoped BigOperators

noncomputable section

theorem dotEuclidean_cauchy (x y : V3) : (dot3 x y)^2≤sq3 x*sq3 y := by
  rw [←sub_nonneg,←cross3_Lagrange]
  exact norm_sq3_nonneg _

theorem sum_geometric_rows_sq {ι : Type*} [Fintype ι] (v : ι → V3) (h c : ι→ℝ)
    (hn : ∀ i, 0≤h i) (cn : ∀ i, 0≤c i)
    (bounds : ∀ i,sq3 (v i)≤h i*c i) :
    sq3 (∑ i,v i)≤(∑ i,h i)*(∑ i,c i) := by
  classical
  let S : V3 := ∑ i,v i
  let r : ι→ℝ := fun i => Real.sqrt (h i)
  let q : ι→ℝ := fun i => Real.sqrt (c i*sq3 S)
  have fs (i : ι) : (r i)^2=h i := Real.sq_sqrt (hn i)
  have gs (i : ι) : (q i)^2=c i*sq3 S := Real.sq_sqrt (mul_nonneg (cn i) (norm_sq3_nonneg _))
  have e (i : ι) : dot3 (v i) S ≤ r i*q i := by
    have H := (dotEuclidean_cauchy (v i) S).trans
        (mul_le_mul_of_nonneg_right (bounds i) (norm_sq3_nonneg _))
    dsimp [r,q]
    rw [←Real.sqrt_mul (hn i), ←mul_assoc]
    exact Real.le_sqrt_of_sq_le H
  have sm : sq3 S = ∑ i,dot3 (v i) S := by
    change dot3 (∑ i,v i) S = _
    simp only [dot3,Finset.sum_apply,Finset.sum_mul,Finset.sum_add_distrib]
  have L : sq3 S ≤ ∑ i,r i*q i := sm ▸ (Finset.sum_le_sum fun i _ => e i)
  have B := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) r q
  simp only [fs,gs,←Finset.sum_mul] at B
  have R := (pow_le_pow_left₀ (norm_sq3_nonneg _) L 2).trans B
  change sq3 S ≤ _
  rcases (norm_sq3_nonneg S).eq_or_lt with z|z
  · rw [←z]
    exact mul_nonneg (Finset.sum_nonneg fun i _ => hn i) (Finset.sum_nonneg fun i _ => cn i)
  · by_contra! bad
    have hb := mul_lt_mul_of_pos_right bad z
    nlinarith only [hb,R]

#print axioms dotEuclidean_cauchy
#print axioms sum_geometric_rows_sq

end
end EMClassification.Tod3.PairedGeometry
