import TOD4_GRAPH_ACTUAL_ODD_EXTENSION_JET_R2
import integration_tod3.StationaryActualTimeChartBasis
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! The actual compact-face reflection and the degree-zero
angular switch in C30R L4006–4014. The switch exchanges the
two closed physical wedges, is smooth off the normal axis,
and does not change either external restriction. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open Tod3.ChartCovariance
open scoped Topology BigOperators ContDiff
noncomputable section

def actualGraphSpacetimeFaceReflect (x : SpaceTimeModel) : SpaceTimeModel :=
  actualAxisRepack.symm (-(actualAxisRepack x).1,actualGraphFaceReflect (actualAxisRepack x).2)

theorem actualGraphSpacetimeFaceReflect_x0 (x : SpaceTimeModel) :
    actualGraphSpacetimeFaceReflect x 0= -x 0 := rfl

theorem actualGraphSpacetimeFaceReflect_x1 (x : SpaceTimeModel) :
    actualGraphSpacetimeFaceReflect x 1= -x 1 := by
  change actualGraphFaceReflect (actualAxisRepack x).2 0= -x 1
  rw [actualGraphFaceReflect_normal]
  rfl

theorem actualGraphSpacetimeFaceReflect_involutive : Function.Involutive actualGraphSpacetimeFaceReflect := by
  intro x
  unfold actualGraphSpacetimeFaceReflect
  rw [ContinuousLinearEquiv.apply_symm_apply,actualGraphFaceReflect_involutive,neg_neg]
  exact actualAxisRepack.symm_apply_apply x

theorem actualGraphSpacetimeFaceReflect_smooth : ContDiff ℝ ∞ actualGraphSpacetimeFaceReflect := by
  have a : ContDiff ℝ ∞ (fun x : SpaceTimeModel=>-(actualAxisRepack x).1) :=
    (contDiff_fst.comp actualAxisRepack.contDiff).neg
  have b : ContDiff ℝ ∞ (fun x : SpaceTimeModel=>actualGraphFaceReflect (actualAxisRepack x).2) :=
    actualGraphFaceReflect.toContinuousLinearEquiv.contDiff.comp (contDiff_snd.comp actualAxisRepack.contDiff)
  exact actualAxisRepack.symm.contDiff.comp (a.prodMk b)

def actualGraphNormalRadius (x : SpaceTimeModel) : ℝ :=
  Real.sqrt ((x 0)^2+(x 1)^2)

def actualGraphFaceAngularRead (x : SpaceTimeModel) : ℝ :=
  2*x 1/actualGraphNormalRadius x

def actualGraphFaceAngularSwitch (x : SpaceTimeModel) : ℝ :=
  (1+Real.smoothTransition (actualGraphFaceAngularRead x)
      -Real.smoothTransition (-actualGraphFaceAngularRead x))/2

theorem actualGraphFaceAngular_read_flip (x : SpaceTimeModel) :
    actualGraphFaceAngularRead (actualGraphSpacetimeFaceReflect x)= -actualGraphFaceAngularRead x := by
  unfold actualGraphFaceAngularRead actualGraphNormalRadius
  rw [actualGraphSpacetimeFaceReflect_x0,actualGraphSpacetimeFaceReflect_x1,neg_sq,neg_sq]
  ring

theorem actualGraphFaceAngular_switch_flip (x : SpaceTimeModel) :
    actualGraphFaceAngularSwitch (actualGraphSpacetimeFaceReflect x)=1-actualGraphFaceAngularSwitch x := by
  unfold actualGraphFaceAngularSwitch
  rw [actualGraphFaceAngular_read_flip,neg_neg]
  ring

theorem actualGraphFaceAngular_switch_box (x : SpaceTimeModel) :
    0≤actualGraphFaceAngularSwitch x ∧ actualGraphFaceAngularSwitch x≤1 := by
  unfold actualGraphFaceAngularSwitch
  have p := Real.smoothTransition.nonneg (actualGraphFaceAngularRead x)
  have q := Real.smoothTransition.le_one (actualGraphFaceAngularRead x)
  have r := Real.smoothTransition.nonneg (-actualGraphFaceAngularRead x)
  have s := Real.smoothTransition.le_one (-actualGraphFaceAngularRead x)
  constructor <;> linarith only [p,q,r,s]

theorem actualGraphFaceAngular_switch_is_one_on_outer_wedge
    (x : SpaceTimeModel) (h : |x 0|≤x 1) (n : 0<actualGraphNormalRadius x) :
    actualGraphFaceAngularSwitch x=1 := by
  have x₁ : 0≤x 1 := (abs_nonneg _).trans h
  have nsq : (actualGraphNormalRadius x)^2=(x 0)^2+(x 1)^2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have b := pow_le_pow_left₀ (abs_nonneg (x 0)) h 2
  rw [sq_abs] at b
  have N : actualGraphNormalRadius x≤2*x 1 := by
    by_contra w
    have d : 0<actualGraphNormalRadius x-2*x 1 := sub_pos.mpr (lt_of_not_ge w)
    have z := mul_pos d (show 0<actualGraphNormalRadius x+2*x 1 by positivity)
    nlinarith only [z,nsq,b,sq_nonneg (x 1)]
  have R : 1≤actualGraphFaceAngularRead x := by
    unfold actualGraphFaceAngularRead
    exact (le_div_iff₀ n).mpr (by simpa only [one_mul] using N)
  unfold actualGraphFaceAngularSwitch
  rw [Real.smoothTransition.one_of_one_le R,Real.smoothTransition.zero_of_nonpos (by linarith only [R])]
  norm_num

theorem actualGraphFaceAngular_switch_smooth_off_normal_axis
    (x : SpaceTimeModel) (h : 0<actualGraphNormalRadius x) :
    ContDiffAt ℝ ∞ actualGraphFaceAngularSwitch x := by
  let v₀ : SpaceTimeModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix4=>ℝ) 0
  let v₁ : SpaceTimeModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix4=>ℝ) 1
  have P : ContDiff ℝ ∞ (fun y=>v₀ y^2+v₁ y^2) :=
    (v₀.contDiff.pow 2).add (v₁.contDiff.pow 2)
  have p₀ : 0<v₀ x^2+v₁ x^2 := Real.sqrt_pos.mp h
  have A : ContDiffAt ℝ ∞ actualGraphNormalRadius x := (P.contDiffAt.sqrt p₀.ne')
  have B : ContDiffAt ℝ ∞ actualGraphFaceAngularRead x :=
    (contDiffAt_const.mul v₁.contDiff.contDiffAt).div A h.ne'
  unfold actualGraphFaceAngularSwitch
  exact ((contDiffAt_const.add (Real.smoothTransition.contDiff.contDiffAt.comp x B)).sub
    (Real.smoothTransition.contDiff.contDiffAt.comp x B.neg)).div_const 2

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraphSpacetimeFaceReflect_involutive
#print axioms EMClassification.Tod4.actualGraphSpacetimeFaceReflect_smooth
#print axioms EMClassification.Tod4.actualGraphFaceAngular_switch_flip
#print axioms EMClassification.Tod4.actualGraphFaceAngular_switch_box
#print axioms EMClassification.Tod4.actualGraphFaceAngular_switch_is_one_on_outer_wedge
#print axioms EMClassification.Tod4.actualGraphFaceAngular_switch_smooth_off_normal_axis
