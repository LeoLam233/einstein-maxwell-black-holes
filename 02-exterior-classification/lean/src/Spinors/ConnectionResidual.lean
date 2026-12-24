import integration_tod3.SpinSmoothEnergyActual
import Mathlib.Tactic.Linarith

/-! C30R L4985–4995. The normalized modified connection tends to
zero from the same scalar and spin residuals. Summing all three
frame directions gives the factor 3/2 in the squared scalar error. -/
namespace EMClassification.Tod3.SpinClifford

open scoped BigOperators
open EMClassification.Tod3.SpinRegularization

noncomputable section

def radialGradientError (F : ℝ) (θ E : Tangent) : Tangent :=
  fun i=>2*F*θ i-F*E i

theorem sqSpin_nonnegative (z : Spin) : 0≤sqSpin z := by
  unfold sqSpin hRe
  nlinarith only [sq_nonneg (z 0).re,sq_nonneg (z 0).im,sq_nonneg (z 1).re,sq_nonneg (z 1).im]

theorem sqSpin_sub_pair_budget (x y : Spin) :
    sqSpin (x-y)≤2*(sqSpin x+sqSpin y) := by
  have p := sqSpin_nonnegative (x+y)
  unfold sqSpin hRe at p ⊢
  simp only [Pi.add_apply,Pi.sub_apply,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im] at p ⊢
  nlinarith only [p]

theorem actual_normalized_parallel_residual (z : Spin) (dz : Fin 3→Spin)
    (θ E : Tangent) (τ : ℝ) (tp : 0<τ) :
    let F := f (sqSpin z) τ
    let r := radialGradientError F θ E
    (∑ i : Fin 3,sqSpin (improvedJet F θ E z dz i)) ≤
      2*(1/F^2)*regularizedDefectSq θ z dz+(3/2)*dot r r := by
  dsimp only
  let F := f (sqSpin z) τ
  let η : Tangent := fun i=>θ i-E i/2
  let q := normalizedSpin F z
  let r := radialGradientError F θ E
  change _ ≤ 2*(1/F^2)*regularizedDefectSq θ z dz+(3/2)*dot r r
  have qr : dot r r=4*F^2*dot η η := by
    simp [r,radialGradientError,η,dot]
    ring
  have η0 : 0≤dot η η := by
    unfold dot
    nlinarith only [sq_nonneg (η 0),sq_nonneg (η 1),sq_nonneg (η 2)]
  have qU : sqSpin q≤F^2 := by
    have h := (actual_spin_normalization_error tp z).1
    exact sub_nonneg.mp h
  have D := mul_le_mul_of_nonneg_left qU η0
  have f_i (i : Fin 3) :
      sqSpin (improvedJet F θ E z dz i) ≤
        2*(sqSpin (dz i-energyCorrection θ z i)/F^2+dot η η*sqSpin q) := by
    rw [actual_improved_spin_connection]
    change sqSpin (normalizedSpin F (dz i-energyCorrection θ z i)-clV η (cl i q))≤_
    have h := sqSpin_sub_pair_budget (normalizedSpin F (dz i-energyCorrection θ z i)) (clV η (cl i q))
    rw [actual_normalized_spin_sq,paired_clifford_norm,actual_clifford_basis_isometry] at h
    exact h
  have C : (∑ i : Fin 3,sqSpin (improvedJet F θ E z dz i)) ≤
      2*(1/F^2)*regularizedDefectSq θ z dz+6*dot η η*sqSpin q := by
    have H := Finset.sum_le_sum (s:=Finset.univ) fun i _=>f_i i
    calc
      _ ≤ ∑ i : Fin 3, 2*(sqSpin (dz i-energyCorrection θ z i)/F^2+dot η η*sqSpin q) := H
      _ = _ := by
        unfold regularizedDefectSq
        simp [Fin.sum_univ_succ]
        ring
  rw [qr]
  exact C.trans (by nlinarith only [D])

#print axioms actual_normalized_parallel_residual

end
end EMClassification.Tod3.SpinClifford
