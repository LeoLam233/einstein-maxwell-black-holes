import EINSTEIN_MAXWELL
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import TOD2_NORM_ACTUAL_TRANSVERSE_VERTICAL_PRICE_IDENTITY_R3

/-! Closure of the exterior derivative of the static
potential U dt, for the true original native partials. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped Matrix BigOperators ContDiff Topology
noncomputable section
set_option maxRecDepth 4600
set_option maxHeartbeats 4000000
local notation "V" => SpaceTimeModel

def mpNativeTimePotentialCurvature (u:V→ℝ) : Cov2 :=
  fun y i j=>chartPartial u y i*(if j=0 then 1 else 0)-
    chartPartial u y j*(if i=0 then 1 else 0)

theorem norm_MP_time_potential_exteriorDeriv_zero_on_same_germ
    (u:V→ℝ) (F:Cov2) (z:V) (reg:ContDiffAt ℝ 2 u z)
    (actual:∀i j:Ix4,(fun y=>F y i j)=ᶠ[𝓝 z] (fun y=>mpNativeTimePotentialCurvature u y i j))
    (i j k:Ix4) :
    exteriorDerivative F z i j k=0 := by
  let hess := fderiv ℝ (fderiv ℝ u) z
  let d : Ix4→ℝ := fun i=>if i=0 then 1 else 0
  have dr := ((reg.fderiv_right (m:=1) (by decide)).differentiableAt (by decide)).hasFDerivAt
  have words (b:Ix4) : HasFDerivAt (fun y=>chartPartial u y b)
      ((ContinuousLinearMap.apply ℝ ℝ (eAxis b)).comp hess) z :=
    (ContinuousLinearMap.apply ℝ ℝ (eAxis b)).hasFDerivAt.comp z dr
  have refl (a b:Ix4) : hess (eAxis a) (eAxis b)=hess (eAxis b) (eAxis a) :=
    reg.isSymmSndFDerivAt (by simp) _ _
  have a (i j k:Ix4) :
      chartPartial (fun y=>F y j k) z i=
      hess (eAxis i) (eAxis j)*d k-hess (eAxis i) (eAxis k)*d j := by
    unfold chartPartial
    rw [(actual j k).fderiv_eq]
    change fderiv ℝ (fun y=>chartPartial u y j*d k-chartPartial u y k*d j) z (eAxis i)=_
    have R := ((words j).mul (hasFDerivAt_const (d k) z)).sub ((words k).mul (hasFDerivAt_const (d j) z))
    have Q := R.fderiv
    change fderiv ℝ (fun y=>chartPartial u y j*d k-chartPartial u y k*d j) z=_ at Q
    rw [Q]
    simp only [_root_.sub_apply,ContinuousLinearMap.comp_apply,_root_.smul_apply,smul_eq_mul,smul_zero,zero_add]
    change d k*hess (eAxis i) (eAxis j)-d j*hess (eAxis i) (eAxis k)=_
    ring
  unfold exteriorDerivative
  rw [a i j k,a j k i,a k i j,refl j i,refl k i,refl k j]
  ring

end
end EMClassification
#print axioms EMClassification.norm_MP_time_potential_exteriorDeriv_zero_on_same_germ
