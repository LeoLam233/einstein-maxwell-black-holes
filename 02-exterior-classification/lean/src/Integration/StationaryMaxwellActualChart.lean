import integration_tod3.StationaryMaxwellExteriorCore
import EINSTEIN_MAXWELL
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.RealDeriv

/-! The §5 auxiliary Maxwell field on an actual open spacetime chart.
The input forms are the same chart fields (no free substitute jets).
The exterior derivative commutator of dΦ' is supplied by C²
symmetry of the actual Fréchet derivative. -/
namespace EMClassification.Tod3.StationaryTransform
open scoped ContDiff
noncomputable section

def dSlot (f : SpaceTimeModel→ℂ) (x : SpaceTimeModel) (i : Ix) : ℂ :=
  fderiv ℝ f x (eAxis i)

def dChartOne (A : SpaceTimeModel→One) (x : SpaceTimeModel) : Ix→One :=
  fun i j => dSlot (fun z=>A z j) x i

def dChartTwo (A : SpaceTimeModel→Two) (x : SpaceTimeModel) : Ix→Two :=
  fun i j k => dSlot (fun z=>A z j k) x i

def chartPotentialOne (f : SpaceTimeModel→ℂ) (x : SpaceTimeModel) : One :=
  fun i=>dSlot f x i

theorem dSlot_mul {f g : SpaceTimeModel→ℂ} {x : SpaceTimeModel} (i : Ix)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dSlot (fun y=>f y*g y) x i=dSlot f x i*g x+f x*dSlot g x i := by
  unfold dSlot
  have h := hf.hasFDerivAt.mul hg.hasFDerivAt
  change HasFDerivAt (fun y=>f y*g y) _ x at h
  rw [h.fderiv]
  simp [mul_comm,add_comm]

theorem dSlot_add {f g : SpaceTimeModel→ℂ} {x : SpaceTimeModel} (i : Ix)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dSlot (fun y=>f y+g y) x i=dSlot f x i+dSlot g x i := by
  unfold dSlot
  have h := hf.hasFDerivAt.add hg.hasFDerivAt
  change HasFDerivAt (fun y=>f y+g y) _ x at h
  rw [h.fderiv]
  rfl

theorem dSlot_sub {f g : SpaceTimeModel→ℂ} {x : SpaceTimeModel} (i : Ix)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dSlot (fun y=>f y-g y) x i=dSlot f x i-dSlot g x i := by
  unfold dSlot
  have h := hf.hasFDerivAt.sub hg.hasFDerivAt
  change HasFDerivAt (fun y=>f y-g y) _ x at h
  rw [h.fderiv]
  rfl

theorem chartPotentialOne_differentiable (f : SpaceTimeModel→ℂ) (x : SpaceTimeModel)
    (hs : ContDiffAt ℝ 2 f x) (i : Ix) :
    DifferentiableAt ℝ (fun y=>chartPotentialOne f y i) x := by
  have hC : ContDiffAt ℝ 1 (fderiv ℝ f) x := hs.fderiv_right (m:=1) (by decide)
  exact (ContinuousLinearMap.apply ℝ ℂ (eAxis i)).differentiableAt.comp x
    (hC.differentiableAt one_ne_zero)

theorem dChart_actual_potential_closed (f : SpaceTimeModel→ℂ) (x : SpaceTimeModel)
    (hs : ContDiffAt ℝ 2 f x) : dOne (dChartOne (chartPotentialOne f) x)=0 := by
  have hC : ContDiffAt ℝ 1 (fderiv ℝ f) x := hs.fderiv_right (m:=1) (by decide)
  have hj (i j : Ix) :
      dSlot (fun y=>chartPotentialOne f y j) x i =
        fderiv ℝ (fderiv ℝ f) x (eAxis i) (eAxis j) := by
    unfold dSlot chartPotentialOne
    let A := ContinuousLinearMap.apply ℝ ℂ (eAxis j)
    have h := A.hasFDerivAt.comp x (hC.differentiableAt one_ne_zero).hasFDerivAt
    change HasFDerivAt (fun y=>fderiv ℝ f y (eAxis j)) _ x at h
    change fderiv ℝ (fun y=>fderiv ℝ f y (eAxis j)) x (eAxis i) = _
    rw [h.fderiv]
    rfl
  funext i j
  unfold dOne dChartOne
  rw [hj,hj,hs.isSymmSndFDerivAt (by simp) (eAxis i) (eAxis j)]
  exact sub_self _

theorem actual_subtractField_derivative (L C : SpaceTimeModel→Two) (Φ : SpaceTimeModel→ℂ)
    (x : SpaceTimeModel)
    (Ld : ∀ i j,DifferentiableAt ℝ (fun y=>L y i j) x)
    (Cd : ∀ i j,DifferentiableAt ℝ (fun y=>C y i j) x)
    (pd : DifferentiableAt ℝ Φ x) :
    dChartTwo (fun y=>subtractComplexField (L y) (C y) (Φ y)) x=
      subtractComplexFieldJet (dChartTwo L x) (dChartTwo C x) (C x) (Φ x) (chartPotentialOne Φ x) := by
  funext i j k
  unfold dChartTwo subtractComplexField subtractComplexFieldJet chartPotentialOne
  change dSlot (fun y=>L y j k-Φ y*C y j k) x i = _
  rw [dSlot_sub i (f:=fun y=>L y j k) (g:=fun y=>Φ y*C y j k) (Ld j k) (pd.mul (Cd j k)), dSlot_mul i pd (Cd j k)]
  ring

theorem actual_newField_derivative (χbar : SpaceTimeModel→ℂ) (w p : SpaceTimeModel→One)
    (Z : SpaceTimeModel→Two) (x : SpaceTimeModel)
    (χd : DifferentiableAt ℝ χbar x)
    (wd : ∀ i,DifferentiableAt ℝ (fun y=>w y i) x)
    (pd : ∀ i,DifferentiableAt ℝ (fun y=>p y i) x)
    (Zd : ∀ i j,DifferentiableAt ℝ (fun y=>Z y i j) x) :
    dChartTwo (fun y=>newField (χbar y) (Z y) (w y) (p y)) x =
      newFieldJet (χbar x) (chartPotentialOne χbar x) (w x) (p x) (Z x)
        (dChartTwo Z x) (dChartOne w x) (dChartOne p x) := by
  funext i j k
  unfold dChartTwo newField newFieldJet wedge11 dChartOne chartPotentialOne
  change dSlot (fun y=>χbar y*Z y j k+(w y j*p y k-w y k*p y j)) x i = _
  rw [dSlot_add i (f:=fun y=>χbar y*Z y j k) (g:=fun y=>w y j*p y k-w y k*p y j)
    (χd.mul (Zd j k)) (((wd j).mul (pd k)).sub ((wd k).mul (pd j))),
    dSlot_sub i (f:=fun y=>w y j*p y k) (g:=fun y=>w y k*p y j) ((wd j).mul (pd k)) ((wd k).mul (pd j)),dSlot_mul i χd (Zd j k),
    dSlot_mul i (wd j) (pd k),dSlot_mul i (wd k) (pd j)]
  ring

theorem actual_auxiliary_closed_on_chart
    (χ χbar Φ : SpaceTimeModel→ℂ) (w T : SpaceTimeModel→One) (L C Cbar : SpaceTimeModel→Two)
    (x : SpaceTimeModel)
    (Ld : ∀ i j,DifferentiableAt ℝ (fun y=>L y i j) x)
    (Cd : ∀ i j,DifferentiableAt ℝ (fun y=>C y i j) x)
    (χd : DifferentiableAt ℝ χbar x) (Φd : ContDiffAt ℝ 2 Φ x)
    (wd : ∀ i,DifferentiableAt ℝ (fun y=>w y i) x)
    (Zs : skew (subtractComplexField (L x) (C x) (Φ x))) (bs : skew (Cbar x))
    (Lc : dTwo (dChartTwo L x)=0) (Cc : dTwo (dChartTwo C x)=0)
    (primitive : ∀ i j,dOne (dChartOne w x) i j=χbar x*C x i j+χ x*Cbar x i j)
    (ct : iTwo (T x) (Cbar x)=chartPotentialOne χbar x)
    (zt : ∀ i,iTwo (T x) (subtractComplexField (L x) (C x) (Φ x)) i=
          χ x*chartPotentialOne Φ x i)
    (orthog : wedge22 (Cbar x) (subtractComplexField (L x) (C x) (Φ x))=0) :
    dTwo (dChartTwo (fun y=>newField (χbar y)
      (subtractComplexField (L y) (C y) (Φ y)) (w y) (chartPotentialOne Φ y)) x)=0 := by
  have pd : DifferentiableAt ℝ Φ x := Φd.differentiableAt (by decide)
  have Zd (i j : Ix) : DifferentiableAt ℝ (fun y=>subtractComplexField (L y) (C y) (Φ y) i j) x :=
    (Ld i j).sub (pd.mul (Cd i j))
  rw [actual_newField_derivative χbar w (chartPotentialOne Φ) _ x χd wd
    (chartPotentialOne_differentiable Φ x Φd) Zd, actual_subtractField_derivative L C Φ x Ld Cd pd]
  exact actual_auxiliary_Maxwell_closed_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ Zs bs Lc Cc
    (dChart_actual_potential_closed Φ x Φd) primitive ct zt orthog

#print axioms dChart_actual_potential_closed
#print axioms actual_subtractField_derivative
#print axioms actual_newField_derivative
#print axioms actual_auxiliary_closed_on_chart
end
end EMClassification.Tod3.StationaryTransform

