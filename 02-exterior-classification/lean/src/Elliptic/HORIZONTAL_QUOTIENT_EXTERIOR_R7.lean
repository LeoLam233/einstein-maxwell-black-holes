import TOD4_SPATIAL_EXTERIOR_PULLBACK_R2
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! The actual exact quotient rule of C30R:
A*Θ=dw+D⁻¹ w∧dD=D d(w/D). It uses a genuine local primitive w,
not a global one nor any prior vanishing period. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def horizontalDivideOne (D : E→ℝ) (w : SectionCovector E) : SectionCovector E :=
  fun y => (D y)⁻¹ • w y

theorem actualDivideOne_exterior (D : E→ℝ) (w : SectionCovector E)
    (x u v : E) (hD : DifferentiableAt ℝ D x) (hw : DifferentiableAt ℝ w x) (hDx : D x ≠ 0) :
    D x*sectionExteriorAt (horizontalDivideOne D w) x u v =
      sectionExteriorAt w x u v + (w x u*fderiv ℝ D x v-w x v*fderiv ℝ D x u)/D x := by
  let Q := horizontalDivideOne D w
  have hQ : DifferentiableAt ℝ Q x := (hD.inv hDx).smul hw
  have h (a b : E) :
      fderiv ℝ Q x a b =
        (fderiv ℝ w x a b*D x-w x b*fderiv ℝ D x a)/(D x)^2 := by
    have hEval := ((ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp x hw.hasFDerivAt)
    have hm : HasFDerivAt (fun y => w y b) ((ContinuousLinearMap.apply ℝ ℝ b).comp (fderiv ℝ w x)) x :=
      hEval
    have hi : HasFDerivAt (fun y => (D y)⁻¹)
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-(D x ^ 2)⁻¹)).comp (fderiv ℝ D x)) x := by
      have aux := (hasDerivAt_inv hDx).hasFDerivAt.comp x hD.hasFDerivAt
      exact aux
    have hp := hm.mul hi
    have hd := congrArg (fun A : E →L[ℝ] ℝ => A a) hp.fderiv
    have hR : (fun y => w y b) * (fun y => (D y)⁻¹) = fun y => w y b/D y := by
      funext y
      exact (div_eq_mul_inv _ _).symm
    rw [hR] at hd
    have hLeft := congrArg (fun A : E →L[ℝ] ℝ => A a)
      ((ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp x hQ.hasFDerivAt).fderiv
    have hEq : ((ContinuousLinearMap.apply ℝ ℝ b) ∘ Q) = fun y => w y b/D y := by
      funext y
      simp [Q,horizontalDivideOne,smul_eq_mul,div_eq_mul_inv,mul_comm]
    rw [hEq] at hLeft
    change fderiv ℝ (fun y => w y b/D y) x a = fderiv ℝ Q x a b at hLeft
    rw [←hLeft]
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.smulRight_apply,one_apply_eq_self,add_apply,smul_apply,
      smul_eq_mul] at hd
    rw [hd]
    field_simp
    ring
  change D x*(fderiv ℝ Q x u v-fderiv ℝ Q x v u) =
    fderiv ℝ w x u v-fderiv ℝ w x v u +
      (w x u*fderiv ℝ D x v-w x v*fderiv ℝ D x u)/D x
  rw [h,h]
  field_simp
  ring

theorem actualRankPull_exterior_primitive (D : E→ℝ) (w : SectionCovector E)
    (x T u v : E) (Θ : E →L[ℝ] E →L[ℝ] ℝ)
    (hD : DifferentiableAt ℝ D x) (hw : DifferentiableAt ℝ w x) (hDx : D x ≠ 0)
    (hΘ : Θ=sectionExteriorAt w x)
    (hSk : ∀ a b, Θ a b = -Θ b a)
    (hT : Θ T = fderiv ℝ D x) :
    Θ (u+(w x u/D x) • T) (v+(w x v/D x) • T) =
      D x*sectionExteriorAt (horizontalDivideOne D w) x u v := by
  have hY (a : E) : Θ T a = fderiv ℝ D x a := congrArg (fun A : E →L[ℝ] ℝ => A a) hT
  have hY' (a : E) : Θ a T = -(fderiv ℝ D x a) := by rw [hSk a T,hY]
  have hTT : Θ T T=0 := by linarith only [hSk T T]
  rw [actualDivideOne_exterior D w x u v hD hw hDx,←hΘ]
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,hTT,hY,hY',mul_zero,add_zero]
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualDivideOne_exterior
#print axioms EMClassification.Tod4.actualRankPull_exterior_primitive