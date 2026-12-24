import C30RSeatEndsTheMixedTimeAndAngularDerivativeOfAnActualSmoothChartFlowIntegratesItsTrueMetricKillingEquationOnEveryMaterialTangentPairR2
import Mathlib.Analysis.Calculus.FDeriv.Mul
open Set Function Filter
open scoped Topology ContDiff
namespace EMClassification.C30RSeatEnds
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "Y" => (ℝ×ℝ)
local notation "G₂" => (Y→L[ℝ]Y→L[ℝ]ℝ)
def originalMaterialMagneticPlaneArea : G₂ :=
 (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)-
 (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)

private theorem originalMaterialMagneticAreaCoordinates(u v:Y):
 originalMaterialMagneticPlaneArea u v=u.1*v.2-u.2*v.1:=rfl

private theorem originalMaterialMagneticPairExpansion(u:Y):
 u=u.1 • ((1,0):Y)+u.2 • ((0,1):Y):=by ext <;>simp

private theorem originalMaterialMagneticTrace(L:Y→L[ℝ]Y)(u v:Y):
 originalMaterialMagneticPlaneArea (L u) v+originalMaterialMagneticPlaneArea u (L v)=
 ((L (1,0)).1+(L (0,1)).2)*originalMaterialMagneticPlaneArea u v:=by
 have ex(a:Y):L a=a.1 • L (1,0)+a.2 • L (0,1):=by
   conv_lhs=>rw [originalMaterialMagneticPairExpansion a,map_add,map_smul,map_smul]
 have px(a:ℝ)(t:Y):(a • t).1=a*t.1:=rfl
 have py(a:ℝ)(t:Y):(a • t).2=a*t.2:=rfl
 rw [ex u,ex v]
 simp only [originalMaterialMagneticAreaCoordinates,Prod.fst_add,Prod.snd_add,px,py,smul_eq_mul]
 ring

private theorem originalMagneticScalarMultipleDerivative {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
 (c : T) (a : Y→ℝ) (a' : Y→L[ℝ]ℝ) (z:Y) (h:HasFDerivAt a a' z) :
 HasFDerivAt (fun y=>a y • c) (a'.smulRight c) z := h.smul_const c

/-- On the actual two angular coordinates the weighted area current satisfies
div(ρV)=0. Combining this exact coordinate equation with V(β)=0 gives the
tensorial transport of βρ dy¹∧dy² on both independently moving legs. -/
theorem the_actual_mass_divergence_and_drift_of_a_magnetic_scalar_pay_the_complete_two_column_Faraday_transport_equation
 (ρ β:Y→ℝ)(V:Y→Y)(z:Y)(q:DifferentiableAt ℝ ρ z)(h:DifferentiableAt ℝ β z)(s:DifferentiableAt ℝ V z)
 (div:fderiv ℝ (fun y=>ρ y*(V y).1) z (1,0)+fderiv ℝ (fun y=>ρ y*(V y).2) z (0,1)=0)
 (kill:fderiv ℝ β z (V z)=0):
 let F:=fun y=>(β y*ρ y) • originalMaterialMagneticPlaneArea
 DifferentiableAt ℝ F z ∧ ∀u v:Y,
 fderiv ℝ F z (V z) u v+F z (fderiv ℝ V z u) v+F z u (fderiv ℝ V z v)=0:=by
 intro F
 let L:=fderiv ℝ V z
 let Tr:=(L (1,0)).1+(L (0,1)).2
 have h1:=((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp z s.hasFDerivAt)
 have h2:=((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp z s.hasFDerivAt)
 have d1:fderiv ℝ (fun y=>ρ y*(V y).1) z (1,0)=ρ z*(L (1,0)).1+(V z).1*fderiv ℝ ρ z (1,0):=by
   exact congrArg (fun m:Y→L[ℝ]ℝ=>m ((1:ℝ),0)) (q.hasFDerivAt.mul h1).fderiv
 have d2:fderiv ℝ (fun y=>ρ y*(V y).2) z (0,1)=ρ z*(L (0,1)).2+(V z).2*fderiv ℝ ρ z (0,1):=by
   exact congrArg (fun m:Y→L[ℝ]ℝ=>m ((0:ℝ),1)) (q.hasFDerivAt.mul h2).fderiv
 rw [d1,d2] at div
 have xp:fderiv ℝ ρ z (V z)=(V z).1*fderiv ℝ ρ z (1,0)+(V z).2*fderiv ℝ ρ z (0,1):=by
   conv_lhs=>rw [originalMaterialMagneticPairExpansion (V z),map_add,map_smul,map_smul]
   rfl
 have zero:fderiv ℝ ρ z (V z)+ρ z*Tr=0:=by rw [xp];dsimp only [Tr];linarith
 have df:HasFDerivAt F ((β z • fderiv ℝ ρ z+ρ z • fderiv ℝ β z).smulRight originalMaterialMagneticPlaneArea) z:=
   originalMagneticScalarMultipleDerivative (T:=G₂) originalMaterialMagneticPlaneArea (β*ρ) _ z (h.hasFDerivAt.mul q.hasFDerivAt)
 refine ⟨df.differentiableAt,?_⟩
 intro u v
 rw [df.fderiv]
 change (β z*fderiv ℝ ρ z (V z)+ρ z*fderiv ℝ β z (V z))*originalMaterialMagneticPlaneArea u v+
    (β z*ρ z)*originalMaterialMagneticPlaneArea (L u) v+(β z*ρ z)*originalMaterialMagneticPlaneArea u (L v)=0
 rw [kill,mul_zero,add_zero]
 calc
  _=β z*(fderiv ℝ ρ z (V z)+ρ z*Tr)*originalMaterialMagneticPlaneArea u v:=by
    have H:=originalMaterialMagneticTrace L u v
    change _=Tr*originalMaterialMagneticPlaneArea u v at H
    linear_combination (β z*ρ z)*H
  _=0:=by rw [zero,mul_zero,zero_mul]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_mass_divergence_and_drift_of_a_magnetic_scalar_pay_the_complete_two_column_Faraday_transport_equation
