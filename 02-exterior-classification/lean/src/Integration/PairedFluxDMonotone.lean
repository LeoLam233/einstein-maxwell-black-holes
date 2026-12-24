import integration_tod3.PairedFluxMargin
import integration_tod3.PairedFluxEndpointPolys
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace EMClassification.PairedFlux

noncomputable def dAtThreshold (δ ℓ x : ℝ) : ℝ :=
  let J := 1 + 2*ℓ
  1 - J*δ^2 + (6-4*ℓ-16*J*δ)*x/5 - 32*ℓ*x^2/25

noncomputable def dDifference (δ ℓ x : ℝ) : ℝ :=
  dAtThreshold δ ℓ x - 3*(W1 δ x-2*ℓ*δ^2)/(5*δ)

theorem dDifference_leading_linear_neg {δ ℓ : ℝ}
    (hδ : 0 < δ) (hell : 0 ≤ ℓ) :
    (6-4*ℓ-16*(1+2*ℓ)*δ)/5 - 3/(5*δ) < 0 := by
  have ha : 0 ≤ ℓ*δ^2 := mul_nonneg hell (sq_nonneg δ)
  have hq : 0 ≤ (4*δ-3/4)^2 := sq_nonneg _
  apply (mul_lt_mul_iff_left₀ (show 0 < 5*δ by linarith)).mp
  have e : ((6-4*ℓ-16*(1+2*ℓ)*δ)/5 - 3/(5*δ))*(5*δ)
      = (6-4*ℓ-16*(1+2*ℓ)*δ)*δ-3 := by
    field_simp [hδ.ne']
  rw [e,zero_mul]
  nlinarith only [ha,hq,mul_nonneg hell hδ.le]

theorem dDifference_anti {δ ℓ x y : ℝ} (hδ : 0 < δ)
    (hell : 0 ≤ ℓ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    dDifference δ ℓ y ≤ dDifference δ ℓ x := by
  have hA := dDifference_leading_linear_neg hδ hell
  have hB : 0 ≤ 32*ℓ/25 := by linarith
  have hy : 0 ≤ y := hx.trans hxy
  have hsq : x^2 ≤ y^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (add_nonneg hx hy)]
  have ha := mul_le_mul_of_nonpos_left hxy hA.le
  have hb := mul_le_mul_of_nonneg_left hsq hB
  have e : dDifference δ ℓ y - dDifference δ ℓ x =
      ((6-4*ℓ-16*(1+2*ℓ)*δ)/5 - 3/(5*δ))*(y-x) -
      (32*ℓ/25)*(y^2-x^2) := by
    unfold dDifference dAtThreshold W1
    dsimp only
    ring
  nlinarith only [e,ha,hb]

end EMClassification.PairedFlux
-- Unchanged original coefficient rows; explicit default-axiom audit anchors.
#print axioms EMClassification.PairedFlux.dDifference_leading_linear_neg
#print axioms EMClassification.PairedFlux.dDifference_anti
