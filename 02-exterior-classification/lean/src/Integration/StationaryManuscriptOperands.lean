import integration_tod3.StationaryLocalPhysicalMaxwell
import integration_tod3.StationaryPrimitiveParameter

/-! Actual fields and original potentials in C30R Proposition 5.
The quotient-proof's original contractions are derived from F,H
and Φ,ℰ on the same stationary chart and coordinate generator. -/
namespace EMClassification.Tod3.StationaryTransform
open scoped BigOperators
noncomputable section

def originalU (Epot : SpaceTimeModel→ℂ) (x : SpaceTimeModel) : ℂ := (1-Epot x)/2
def originalW (Epot : SpaceTimeModel→ℂ) (x : SpaceTimeModel) : ℂ := 1-originalU Epot x
def manuscriptChi (Epot : SpaceTimeModel→ℂ) (s : ℂ) (x : SpaceTimeModel) : ℂ :=
  originalU Epot x+s*originalW Epot x
def manuscriptC (H : SpaceTimeModel→Two) (s : ℂ) (x : SpaceTimeModel) : Two :=
  scaleForm ((s-1)/2) (H x)
def manuscriptL₂ (H : SpaceTimeModel→Two) (a : ℂ) (x : SpaceTimeModel) : Two :=
  scaleForm (-a/2) (H x)
def manuscriptV₂ (Epot : SpaceTimeModel→ℂ) (a : ℂ) (x : SpaceTimeModel) : ℂ :=
  -a*originalW Epot x

theorem actual_dSlot_const (q : ℂ) (x : SpaceTimeModel) (i : Ix) :
    dSlot (fun _=>q) x i=0 := by simp [dSlot]

theorem actual_chartPotentialOne_affine (f : SpaceTimeModel→ℂ) (a b : ℂ)
    (x : SpaceTimeModel) (hd : DifferentiableAt ℝ f x) (i : Ix) :
    chartPotentialOne (fun y=>b+a*f y) x i=a*chartPotentialOne f x i := by
  have hd₀ : DifferentiableAt ℝ (fun _ : SpaceTimeModel=>a) x := differentiableAt_const _
  have hdb : DifferentiableAt ℝ (fun _ : SpaceTimeModel=>b) x := differentiableAt_const _
  unfold chartPotentialOne
  rw [dSlot_add i (f:=fun _=>b) (g:=fun y=>a*f y) hdb (hd₀.mul hd),
    dSlot_mul i hd₀ hd,actual_dSlot_const,actual_dSlot_const,zero_mul,zero_add,zero_add]

theorem actual_manuscriptChi_gradient (Epot : SpaceTimeModel→ℂ) (s : ℂ) (x : SpaceTimeModel)
    (hd : DifferentiableAt ℝ Epot x) (i : Ix) :
    chartPotentialOne (manuscriptChi Epot s) x i=((s-1)/2)*chartPotentialOne Epot x i := by
  have e : manuscriptChi Epot s=(fun y=>(1+s)/2+(s-1)/2*Epot y) := by
    funext y; simp only [manuscriptChi,originalW,originalU]; ring
  rw [e,actual_chartPotentialOne_affine Epot _ _ x hd]

theorem actual_manuscriptV₂_gradient (Epot : SpaceTimeModel→ℂ) (a : ℂ) (x : SpaceTimeModel)
    (hd : DifferentiableAt ℝ Epot x) (i : Ix) :
    chartPotentialOne (manuscriptV₂ Epot a) x i=(-a/2)*chartPotentialOne Epot x i := by
  have e : manuscriptV₂ Epot a=(fun y=> -a/2+(-a/2)*Epot y) := by
    funext y; simp only [manuscriptV₂,originalW,originalU]; ring
  rw [e,actual_chartPotentialOne_affine Epot _ _ x hd]

theorem actual_iTwo_const_scale (T : One) (Q : Two) (q : ℂ) (i : Ix) :
    iTwo T (scaleForm q Q) i=q*iTwo T Q i := by
  unfold iTwo scaleForm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  ring

theorem actual_manuscript_initial_contractions (Epot : SpaceTimeModel→ℂ)
    (H : SpaceTimeModel→Two) (T : One) (s a : ℂ) (x : SpaceTimeModel)
    (hd : DifferentiableAt ℝ Epot x) (hH : iTwo T (H x)=chartPotentialOne Epot x) :
    iTwo T (manuscriptC H s x)=chartPotentialOne (manuscriptChi Epot s) x ∧
    iTwo T (manuscriptL₂ H a x)=chartPotentialOne (manuscriptV₂ Epot a) x := by
  constructor
  · funext i
    unfold manuscriptC
    rw [actual_iTwo_const_scale,hH,actual_manuscriptChi_gradient Epot s x hd]
  · funext i
    unfold manuscriptL₂
    rw [actual_iTwo_const_scale,hH,actual_manuscriptV₂_gradient Epot a x hd]

theorem actual_const_scale_complex_closed (H : SpaceTimeModel→Two) (q : ℂ) (x : SpaceTimeModel)
    (reg : ∀ i j,DifferentiableAt ℝ (fun y=>H y i j) x) (closed : dTwo (dChartTwo H x)=0) :
    dTwo (dChartTwo (fun y=>scaleForm q (H y)) x)=0 := by
  have hh : DifferentiableAt ℝ (fun _ : SpaceTimeModel=>q) x := differentiableAt_const _
  have hd (i j k : Ix) :
      dChartTwo (fun y=>scaleForm q (H y)) x i j k=q*dChartTwo H x i j k := by
    change dSlot (fun y=>q*H y j k) x i = _
    rw [dSlot_mul i hh (reg j k),actual_dSlot_const,zero_mul,zero_add]
    rfl
  funext i j k
  unfold dTwo
  simp only [hd,←mul_add]
  have h := congrArg (fun Z : Three=>Z i j k) closed
  change dChartTwo H x i j k+dChartTwo H x j k i+dChartTwo H x k i j=0 at h
  rw [h,mul_zero]
  rfl

#print axioms actual_manuscriptChi_gradient
#print axioms actual_manuscriptV₂_gradient
#print axioms actual_manuscript_initial_contractions
#print axioms actual_const_scale_complex_closed
end
end EMClassification.Tod3.StationaryTransform

