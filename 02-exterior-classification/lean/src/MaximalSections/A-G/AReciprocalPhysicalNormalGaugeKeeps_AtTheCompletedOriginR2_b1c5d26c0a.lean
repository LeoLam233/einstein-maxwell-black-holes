import C30RSeatEndsTheFixedNormalExponentialOfTheVerySameMissingArmHasTheIdentityFullPhysicalFourColumnDifferentialAtItsOwnAngularCenter
import C30RTod5OneFiniteCoverOfTheActualMixedAngularComponentPaysTheSameRelativeClockOnItsEntireTrueStationaryTailR3

namespace EMClassification.C30RSeatEnds
open Set Filter Topology Function Matrix ClassificationInput Tod4 Tod3.RestHarmonic
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "E" => C30RTod5BalancedNormalCoord
local notation "Ω" => (ℝ×ℝ)

def c30rTod5LiftArmScreen (v:Ω):SpaceTimeModel:=v.1 • eAxis 2+v.2 • eAxis 3
def c30rTod5OrientedArmAxis (up:Bool)(i:Bool):SpaceTimeModel:=
  if up=i then eAxis 0 else eAxis 1

/-- This is the written input of the very same named Fermi exponential:
both reciprocal scales are evaluated at the named original angle and
the past ordinary arm exchanges the two normal columns. -/
def c30rTod5ReciprocalFermiCoordinate (up:Bool)(a:Ω→ℝ)(z:E):SpaceTimeModel:=
  (z.1*a z.2.2) • c30rTod5OrientedArmAxis up true+
  (z.2.1*(a z.2.2)⁻¹) • c30rTod5OrientedArmAxis up false+c30rTod5LiftArmScreen z.2.2

private def sameArmNormalA : E→L[ℝ]ℝ:=ContinuousLinearMap.fst ℝ ℝ (ℝ×Ω)
private def sameArmNormalB : E→L[ℝ]ℝ:=(ContinuousLinearMap.fst ℝ ℝ Ω).comp
  (ContinuousLinearMap.snd ℝ ℝ (ℝ×Ω))
private def sameArmAngle : E→L[ℝ]Ω:=(ContinuousLinearMap.snd ℝ ℝ Ω).comp
  (ContinuousLinearMap.snd ℝ ℝ (ℝ×Ω))

theorem c30rTod5_the_two_named_original_signed_normal_coordinates_keep_their_literal_positive_germ_and_smooth_reciprocal_gauge
    (up:Bool) (a:Ω→ℝ) (V:Set Ω) (Vo:IsOpen V) (as:ContDiffOn ℝ ∞ a V)
    (ap:∀y∈V,0<a y) :
    ContDiffOn ℝ ∞ (c30rTod5ReciprocalFermiCoordinate up a) (sameArmAngle ⁻¹' V) ∧
    ∀z:E, let p:=c30rTod5ReciprocalFermiCoordinate up a z
      p 0=(if up then z.1*a z.2.2 else z.2.1*(a z.2.2)⁻¹) ∧
      p 1=(if up then z.2.1*(a z.2.2)⁻¹ else z.1*a z.2.2) ∧
      (p 2,p 3)=z.2.2 := by
  constructor
  · have a':ContDiffOn ℝ ∞ (a∘sameArmAngle) (sameArmAngle ⁻¹' V):=
      as.comp sameArmAngle.contDiff.contDiffOn (fun _ p=>p)
    have b':ContDiffOn ℝ ∞ (fun z:E=>(a z.2.2)⁻¹) (sameArmAngle ⁻¹' V):=
      a'.inv (fun z h=>(ap z.2.2 h).ne')
    have u:ContDiffOn ℝ ∞ (fun z:E=>z.1*a z.2.2) (sameArmAngle ⁻¹' V):=sameArmNormalA.contDiff.contDiffOn.mul a'
    have v:ContDiffOn ℝ ∞ (fun z:E=>z.2.1*(a z.2.2)⁻¹) (sameArmAngle ⁻¹' V):=sameArmNormalB.contDiff.contDiffOn.mul b'
    have w:ContDiff ℝ ∞ (fun z:E=>c30rTod5LiftArmScreen z.2.2):=by
      change ContDiff ℝ ∞ (fun z:E=>z.2.2.1 • eAxis 2+z.2.2.2 • eAxis 3)
      fun_prop
    exact ((u.smul contDiffOn_const).add (v.smul contDiffOn_const)).add w.contDiffOn
  · intro z
    cases up <;> simp [c30rTod5ReciprocalFermiCoordinate,c30rTod5OrientedArmAxis,c30rTod5LiftArmScreen,eAxis]

/-- At the actual zero plane, the angular derivative of the scalar gauge
is multiplied by a zero normal parameter. Hence it contributes no
mixed jet; the product of the two derivative multipliers is exactly one. -/
theorem c30rTod5_the_reciprocal_native_arm_gauge_differentiates_to_the_exact_two_normal_scales_and_unchanged_angle_at_the_vertex
    (up:Bool)(a:Ω→ℝ)(y:Ω) (as:ContDiffAt ℝ ∞ a y) (ap:0<a y) :
    let x:E:=(0,(0,y))
    let Z:=c30rTod5ReciprocalFermiCoordinate up a
    Z x=c30rTod5LiftArmScreen y ∧
    ∀u:E,fderiv ℝ Z x u=
      (u.1*a y) • c30rTod5OrientedArmAxis up true+
      (u.2.1*(a y)⁻¹) • c30rTod5OrientedArmAxis up false+c30rTod5LiftArmScreen u.2.2 := by
  intro x Z
  have sa:ContDiffAt ℝ ∞ (a∘sameArmAngle) x:=as.comp x sameArmAngle.contDiff.contDiffAt
  have sb:ContDiffAt ℝ ∞ (fun z:E=>(a z.2.2)⁻¹) x:=sa.inv ap.ne'
  have u:HasFDerivAt (fun z:E=>z.1*a z.2.2) (a y • sameArmNormalA) x:=by
    have q:=sameArmNormalA.hasFDerivAt.mul (sa.differentiableAt (by simp)).hasFDerivAt
    change HasFDerivAt (fun z:E=>z.1*a z.2.2)
      ((sameArmNormalA x) • fderiv ℝ (a∘sameArmAngle) x+(a y) • sameArmNormalA) x at q
    have z:sameArmNormalA x=0:=rfl
    simpa only [z,zero_smul,zero_add] using q
  have v:HasFDerivAt (fun z:E=>z.2.1*(a z.2.2)⁻¹) ((a y)⁻¹ • sameArmNormalB) x:=by
    have q:=sameArmNormalB.hasFDerivAt.mul (sb.differentiableAt (by simp)).hasFDerivAt
    change HasFDerivAt (fun z:E=>z.2.1*(a z.2.2)⁻¹)
      ((sameArmNormalB x) • fderiv ℝ (fun z:E=>(a z.2.2)⁻¹) x+(a y)⁻¹ • sameArmNormalB) x at q
    have z:sameArmNormalB x=0:=rfl
    simpa only [z,zero_smul,zero_add] using q
  let X₂:Ω→L[ℝ]ℝ:=ContinuousLinearMap.fst ℝ ℝ ℝ
  let X₃:Ω→L[ℝ]ℝ:=ContinuousLinearMap.snd ℝ ℝ ℝ
  let A₂:Ω→L[ℝ]SpaceTimeModel:=(ContinuousLinearMap.toSpanSingleton ℝ (eAxis 2)).comp X₂+
    (ContinuousLinearMap.toSpanSingleton ℝ (eAxis 3)).comp X₃
  let L:=A₂.comp sameArmAngle
  have ld:HasFDerivAt (fun z:E=>c30rTod5LiftArmScreen z.2.2) L x:=L.hasFDerivAt
  have der:=((u.smul (hasFDerivAt_const (c:=c30rTod5OrientedArmAxis up true) x)).add
    (v.smul (hasFDerivAt_const (c:=c30rTod5OrientedArmAxis up false) x))).add ld
  refine ⟨?_,?_⟩
  · simp [Z,x,c30rTod5ReciprocalFermiCoordinate]
  · intro q
    have h:=congrArg (fun A:E→L[ℝ]SpaceTimeModel=>A q) der.fderiv
    simp only [_root_.add_apply,_root_.smul_apply,smul_zero,zero_add,ContinuousLinearMap.smulRight_apply,
      smul_eq_mul] at h
    change fderiv ℝ Z x q=
      ((a y * q.1) • c30rTod5OrientedArmAxis up true)+
      (((a y)⁻¹*q.2.1) • c30rTod5OrientedArmAxis up false)+c30rTod5LiftArmScreen q.2.2 at h
    simpa only [mul_comm (a y) q.1,mul_comm (a y)⁻¹ q.2.1] using h

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod5_the_two_named_original_signed_normal_coordinates_keep_their_literal_positive_germ_and_smooth_reciprocal_gauge
#print axioms EMClassification.C30RSeatEnds.c30rTod5_the_reciprocal_native_arm_gauge_differentiates_to_the_exact_two_normal_scales_and_unchanged_angle_at_the_vertex
