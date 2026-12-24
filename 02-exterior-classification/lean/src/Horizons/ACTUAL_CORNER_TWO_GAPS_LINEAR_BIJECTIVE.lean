import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.LinearCombination

open Function
namespace EMClassification
noncomputable section
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Replace the two actual vertical coordinates by the two original
height gaps. A nonzero gap slope makes the physical derivative
invertible while keeping the genuine transverse parameter fixed. -/
def originalCornerTwoGapsLinear (P Q : (Y × ℝ) →L[ℝ] ℝ) :
    ((Y × ℝ) × ℝ) →L[ℝ] (Y × (ℝ × ℝ)) :=
  let D := ContinuousLinearMap.fst ℝ (Y × ℝ) ℝ
  let t := ContinuousLinearMap.snd ℝ (Y × ℝ) ℝ
  ((ContinuousLinearMap.fst ℝ Y ℝ).comp D).prod
    ((t-Q.comp D).prod (P.comp D-t))

theorem original_corner_exact_two_gaps_derivative_bijective
    (P Q : (Y × ℝ) →L[ℝ] ℝ)
    (hGap : P (0,1)-Q (0,1) ≠ 0) :
    Bijective (originalCornerTwoGapsLinear P Q) := by
  constructor
  · intro x y hxy
    have hY := congrArg Prod.fst hxy
    change x.1.1 = y.1.1 at hY
    have hQ := congrArg (fun v : Y × (ℝ × ℝ) => v.2.1) hxy
    have hP := congrArg (fun v : Y × (ℝ × ℝ) => v.2.2) hxy
    change x.2-Q x.1 = y.2-Q y.1 at hQ
    change P x.1-x.2 = P y.1-y.2 at hP
    have hSame : x.1-y.1 = (x.1.2-y.1.2) • ((0,1):Y × ℝ) := by
      ext <;> simp [hY]
    have hGap₀ : P x.1-P y.1-Q x.1+Q y.1 = 0 := by
      linarith only [hQ,hP]
    have hp : P x.1-P y.1 = (x.1.2-y.1.2)*P (0,1) := by
      rw [←map_sub,hSame,map_smul,smul_eq_mul]
    have hq : Q x.1-Q y.1 = (x.1.2-y.1.2)*Q (0,1) := by
      rw [←map_sub,hSame,map_smul,smul_eq_mul]
    have hProd : (x.1.2-y.1.2)*(P (0,1)-Q (0,1)) = 0 := by
      linarith only [hp,hq,hGap₀]
    have hZ := sub_eq_zero.mp ((mul_eq_zero.mp hProd).resolve_right hGap)
    have hS : x.1 = y.1 := Prod.ext hY hZ
    refine Prod.ext hS ?_
    rw [hS] at hQ
    linarith only [hQ]
  · intro w
    let y := w.1
    let a := w.2.1
    let b := w.2.2
    let z := (a+b-(P (y,0)-Q (y,0)))/(P (0,1)-Q (0,1))
    let t := a+Q (y,z)
    have hsplit : ((y,z):Y × ℝ) = (y,0)+z • ((0,1):Y × ℝ) := by
      ext <;> simp
    have hp : P (y,z) = P (y,0)+z*P (0,1) := by
      conv_lhs => rw [hsplit]
      rw [map_add,map_smul,smul_eq_mul]
    have hq : Q (y,z) = Q (y,0)+z*Q (0,1) := by
      conv_lhs => rw [hsplit]
      rw [map_add,map_smul,smul_eq_mul]
    have hZ : z*(P (0,1)-Q (0,1))=a+b-(P (y,0)-Q (y,0)) :=
      div_mul_cancel₀ _ hGap
    refine ⟨((y,z),t),Prod.ext rfl (Prod.ext ?_ ?_)⟩
    · change a+Q (y,z)-Q (y,z) = a
      ring
    · change P (y,z)-(a+Q (y,z)) = b
      linarith only [hp,hq,hZ]

end
end EMClassification
#print axioms EMClassification.original_corner_exact_two_gaps_derivative_bijective
