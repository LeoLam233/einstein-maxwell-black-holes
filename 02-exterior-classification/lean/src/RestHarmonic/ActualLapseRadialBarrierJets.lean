import integration_tod3.RestActualLapsePrincipalDrift
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! A genuine radial exponential barrier in the original
three-dimensional written chart. Every derivative is a true
Fréchet coordinate derivative, including the lower-order drift. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function Tod4 SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

def restMassLapseBarrierRadiusSquared (y x : SpaceModel) : ℝ :=
  ∑ j : Ix3,(x j-y j)^2

def restMassLapseAnnularBarrier (y : SpaceModel) (a R : ℝ) (x : SpaceModel) : ℝ :=
  Real.exp (-a*restMassLapseBarrierRadiusSquared y x)-Real.exp (-a*R^2)

theorem rest_mass_actual_barrier_radius_smooth (y : SpaceModel) :
    ContDiff ℝ ∞ (restMassLapseBarrierRadiusSquared y) := by
  unfold restMassLapseBarrierRadiusSquared
  apply ContDiff.sum
  intro i _
  let P : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) i
  exact (P.contDiff.sub contDiff_const).pow 2

theorem rest_mass_actual_barrier_radius_first (y x : SpaceModel) (i : Ix3) :
    normCutSpatialPartial (restMassLapseBarrierRadiusSquared y) x i=2*(x i-y i) := by
  let P := fun j : Ix3=>(PiLp.proj 2 (fun _ : Ix3=>ℝ) j : SpaceModel→L[ℝ]ℝ)
  have H (j : Ix3) := (((P j).hasFDerivAt (x:=x)).sub_const (y j)).pow 2
  have D := HasFDerivAt.fun_sum (u:=Finset.univ) (fun j _=>H j)
  change fderiv ℝ (restMassLapseBarrierRadiusSquared y) x (endUnitAxis i)=_
  change HasFDerivAt (restMassLapseBarrierRadiusSquared y) _ x at D
  rw [D.fderiv]
  simp only [_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
  have Hj (j : Ix3) : P j (endUnitAxis i)=if i=j then 1 else 0 := rfl
  simp [Hj]
  rfl

theorem rest_mass_actual_annular_barrier_smooth (y : SpaceModel) (a R : ℝ) :
    ContDiff ℝ ∞ (restMassLapseAnnularBarrier y a R) := by
  unfold restMassLapseAnnularBarrier
  exact ((contDiff_const.mul (rest_mass_actual_barrier_radius_smooth y)).exp).sub contDiff_const

theorem rest_mass_actual_annular_barrier_true_first
    (y x : SpaceModel) (a R : ℝ) (i : Ix3) :
    normCutSpatialPartial (restMassLapseAnnularBarrier y a R) x i=
      -2*a*(x i-y i)*Real.exp (-a*restMassLapseBarrierRadiusSquared y x) := by
  let f := restMassLapseBarrierRadiusSquared y
  have D := ((((rest_mass_actual_barrier_radius_smooth y).differentiable (by simp) x).hasFDerivAt.const_mul
    (-a)).exp).sub_const (Real.exp (-a*R^2))
  change HasFDerivAt (restMassLapseAnnularBarrier y a R) _ x at D
  have H : fderiv ℝ f x (endUnitAxis i)=2*(x i-y i) := rest_mass_actual_barrier_radius_first y x i
  unfold normCutSpatialPartial
  rw [D.fderiv]
  change Real.exp (-a*f x)*(-a*(fderiv ℝ f x (endUnitAxis i)))=_
  rw [H]
  ring

theorem rest_mass_actual_annular_barrier_true_second
    (y x : SpaceModel) (a R : ℝ) (i j : Ix3) :
    restMassLapseSpatialSecond (restMassLapseAnnularBarrier y a R) x i j=
      2*a*Real.exp (-a*restMassLapseBarrierRadiusSquared y x)*
      (2*a*(x i-y i)*(x j-y j)-(if i=j then 1 else 0)) := by
  let f := restMassLapseBarrierRadiusSquared y
  let P : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) j
  let E := fun z=>Real.exp (-a*f z)
  have eD := (((rest_mass_actual_barrier_radius_smooth y).differentiable (by simp) x).hasFDerivAt.const_mul
    (-a)).exp
  have D := ((P.hasFDerivAt.sub_const (y j)).const_mul (-2*a)).mul eD
  have rr := funext (fun z=>rest_mass_actual_annular_barrier_true_first y z a R j)
  unfold restMassLapseSpatialSecond
  rw [rr]
  change HasFDerivAt (fun z=> -2*a*(z j-y j)*E z) _ x at D
  have H : fderiv ℝ (restMassLapseBarrierRadiusSquared y) x (endUnitAxis i)=2*(x i-y i) :=
    rest_mass_actual_barrier_radius_first y x i
  have J : P (endUnitAxis i)=if i=j then 1 else 0 := rfl
  unfold normCutSpatialPartial
  rw [D.fderiv]
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,J]
  rw [H,show P x=x j from rfl]
  ring

#print axioms rest_mass_actual_barrier_radius_first
#print axioms rest_mass_actual_annular_barrier_true_first
#print axioms rest_mass_actual_annular_barrier_true_second
end
end EMClassification.Tod3.RestHarmonic
