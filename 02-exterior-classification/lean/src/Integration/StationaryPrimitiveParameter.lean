import integration_tod3.StationaryThetaActual
import integration_tod3.StationaryRotationCoefficients

/-! An interpolation proof of the polynomial primitive family in
C30R L3058–3064. Only the two already closed true forms at s=0 and
s=1/2 are integrated. Their degree-two family recovers Θ_s and
1-D_s at every s, and one closed basic correction can fit w_*.
No new global primitive or division by the stationary norm. -/
namespace EMClassification.Tod3.StationaryTransform
open scoped BigOperators
noncomputable section

def thetaBlendZero (s : ℂ) : ℂ := (s-1)*(2*s-1)
def thetaBlendHalf (s : ℂ) : ℂ := -4*s*(s-1)

theorem stationary_quadratic_blend (A B s : ℂ) :
    (s-1)*(A+s*B)=thetaBlendZero s*((0-1)*(A+0*B))+
      thetaBlendHalf s*((1/2-1)*(A+(1/2)*B)) := by
  unfold thetaBlendZero thetaBlendHalf
  ring

def algebraThetaEntry (U W Ubar Wbar H Hbar s : ℂ) : ℂ :=
  (Ubar+s*Wbar)*((s-1)/2*H)+(U+s*W)*((s-1)/2*Hbar)

theorem stationary_actualTheta_blend (U W Ubar Wbar H Hbar s : ℂ) :
    algebraThetaEntry U W Ubar Wbar H Hbar s =
      thetaBlendZero s*algebraThetaEntry U W Ubar Wbar H Hbar 0+
      thetaBlendHalf s*algebraThetaEntry U W Ubar Wbar H Hbar (1/2) := by
  unfold algebraThetaEntry thetaBlendZero thetaBlendHalf
  ring

def algebraD (U W Ubar Wbar s : ℂ) : ℂ := (U+s*W)*(Ubar+s*Wbar)

theorem stationary_actualD_blend (U W Ubar Wbar s : ℂ)
    (h : U+W=1) (hb : Ubar+Wbar=1) :
    1-algebraD U W Ubar Wbar s =
      thetaBlendZero s*(1-algebraD U W Ubar Wbar 0)+
      thetaBlendHalf s*(1-algebraD U W Ubar Wbar (1/2)) := by
  have hu : U=1-W := by linear_combination h
  have huv : Ubar=1-Wbar := by linear_combination hb
  subst U Ubar
  unfold algebraD thetaBlendZero thetaBlendHalf
  ring

def blendPrimitive (s : ℂ) (w₀ wh : SpaceTimeModel→One) (x : SpaceTimeModel) : One :=
  fun i=>thetaBlendZero s*w₀ x i+thetaBlendHalf s*wh x i

theorem actual_blend_primitive_slots (s : ℂ) (w₀ wh : SpaceTimeModel→One) (x : SpaceTimeModel)
    (reg₀ : ∀ i,DifferentiableAt ℝ (fun y=>w₀ y i) x)
    (regh : ∀ i,DifferentiableAt ℝ (fun y=>wh y i) x) (i j : Ix) :
    dOne (dChartOne (blendPrimitive s w₀ wh) x) i j =
      thetaBlendZero s*dOne (dChartOne w₀ x) i j+
        thetaBlendHalf s*dOne (dChartOne wh x) i j := by
  have d (i j : Ix) : dChartOne (blendPrimitive s w₀ wh) x i j =
      thetaBlendZero s*dChartOne w₀ x i j+thetaBlendHalf s*dChartOne wh x i j := by
    change dSlot (fun y=>thetaBlendZero s*w₀ y j+thetaBlendHalf s*wh y j) x i = _
    have h₀ : DifferentiableAt ℝ (fun _ : SpaceTimeModel=>thetaBlendZero s) x := differentiableAt_const _
    have hh : DifferentiableAt ℝ (fun _ : SpaceTimeModel=>thetaBlendHalf s) x := differentiableAt_const _
    rw [dSlot_add i (f:=fun y=>thetaBlendZero s*w₀ y j)
      (g:=fun y=>thetaBlendHalf s*wh y j) (h₀.mul (reg₀ j)) (hh.mul (regh j)),
       dSlot_mul i h₀ (reg₀ j),dSlot_mul i hh (regh j)]
    unfold dChartOne dSlot
    simp
  unfold dOne
  rw [d,d]
  ring

theorem actual_blend_primitive_time (s U W Ubar Wbar : ℂ) (w₀ wh : SpaceTimeModel→One)
    (x : SpaceTimeModel) (T : One) (h : U+W=1) (hb : Ubar+Wbar=1)
    (h₀ : (∑ i,T i*w₀ x i)=1-algebraD U W Ubar Wbar 0)
    (hh : (∑ i,T i*wh x i)=1-algebraD U W Ubar Wbar (1/2)) :
    (∑ i,T i*blendPrimitive s w₀ wh x i)=1-algebraD U W Ubar Wbar s := by
  rw [stationary_actualD_blend U W Ubar Wbar s h hb,←h₀,←hh]
  unfold blendPrimitive
  simp only [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  ring

def fitPrimitive (s target : ℂ) (w₀ wh wStar : SpaceTimeModel→One)
    (x : SpaceTimeModel) : One :=
  fun i=>blendPrimitive s w₀ wh x i+(wStar x i-blendPrimitive target w₀ wh x i)

theorem actual_fitPrimitive_target (s : ℂ) (w₀ wh wStar : SpaceTimeModel→One) :
    fitPrimitive s s w₀ wh wStar=wStar := by
  funext x i
  unfold fitPrimitive
  ring

#print axioms stationary_actualTheta_blend
#print axioms stationary_actualD_blend
#print axioms actual_blend_primitive_slots
#print axioms actual_blend_primitive_time
#print axioms actual_fitPrimitive_target
end
end EMClassification.Tod3.StationaryTransform

