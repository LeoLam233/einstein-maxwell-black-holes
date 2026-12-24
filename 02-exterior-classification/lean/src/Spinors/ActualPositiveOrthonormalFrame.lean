import integration_tod3.SpinActualDiracDivergence
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! An actual positive 3-metric gives a positively oriented coframe
by the triangular square root, with no choice of comparison metric.
Its columns are the same physical frame data used in the written
spin and Dirac operators. -/
namespace EMClassification.Tod3.SpinClifford
open scoped BigOperators
noncomputable section

abbrev SpinRealMatrix := Matrix (Fin 3) (Fin 3) ℝ

def cholP (g : SpinRealMatrix) : ℝ := Real.sqrt (g 0 0)
def cholQ (g : SpinRealMatrix) : ℝ := g 0 1/cholP g
def cholR (g : SpinRealMatrix) : ℝ := g 0 2/cholP g
def cholS2 (g : SpinRealMatrix) : ℝ := g 1 1-(cholQ g)^2
def cholS (g : SpinRealMatrix) : ℝ := Real.sqrt (cholS2 g)
def cholU (g : SpinRealMatrix) : ℝ := (g 1 2-cholQ g*cholR g)/cholS g
def cholW2 (g : SpinRealMatrix) : ℝ := g 2 2-(cholR g)^2-(cholU g)^2
def cholW (g : SpinRealMatrix) : ℝ := Real.sqrt (cholW2 g)

def actualSpinCoframe (g : SpinRealMatrix) : SpinRealMatrix :=
  !![cholP g,cholQ g,cholR g;0,cholS g,cholU g;0,0,cholW g]

def spinPhysicalQuadratic (g : SpinRealMatrix) (v : Tangent) : ℝ :=
  ∑ i,∑ j,g i j*v i*v j

theorem actual_spin_cholesky_coefficients
    (g : SpinRealMatrix) (sym : ∀ i j,g i j=g j i)
    (pos : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic g v) :
    0<g 0 0 ∧ 0<cholS2 g ∧ 0<cholW2 g ∧
      g 0 0=(cholP g)^2 ∧ g 0 1=cholP g*cholQ g ∧
      g 0 2=cholP g*cholR g ∧ g 1 1=(cholQ g)^2+(cholS g)^2 ∧
      g 1 2=cholQ g*cholR g+cholS g*cholU g ∧
      g 2 2=(cholR g)^2+(cholU g)^2+(cholW g)^2 := by
  let a := cholP g
  let b := cholQ g
  let c := cholR g
  let d := cholS g
  let e := cholU g
  have p00 : 0<g 0 0 := by
    have H := pos ![1,0,0] (fun K=>by have h := congrFun K 0; norm_num at h)
    simpa [spinPhysicalQuadratic,Fin.sum_univ_succ] using H
  have ap : 0<a := Real.sqrt_pos.2 p00
  have g00 : g 0 0=a^2 := (Real.sq_sqrt p00.le).symm
  have g01 : g 0 1=a*b := by unfold a b cholQ; field_simp [show cholP g≠0 from ap.ne']
  have g02 : g 0 2=a*c := by unfold a c cholR; field_simp [show cholP g≠0 from ap.ne']
  have eq (x y z : ℝ) :
      spinPhysicalQuadratic g ![x,y,z]=
        g 0 0*x^2+g 1 1*y^2+g 2 2*z^2+2*g 0 1*x*y+2*g 0 2*x*z+2*g 1 2*y*z := by
    simp only [spinPhysicalQuadratic,Fin.sum_univ_succ]
    simp [←sym 0 1,←sym 0 2,←sym 1 2]
    ring
  have sx : 0<cholS2 g := by
    let v : Tangent := ![-b/a,1,0]
    have p := pos v (fun h=>by have t := congrFun h 1; norm_num [v] at t)
    unfold v at p
    rw [eq,g00,g01] at p
    have r : a^2*(-b/a)^2+g 1 1*1^2+g 2 2*0^2+2*(a*b)*(-b/a)*1+
        2*g 0 2*(-b/a)*0+2*g 1 2*1*0=cholS2 g := by
      change _=g 1 1-b^2
      field_simp [ap.ne']
      ring
    rwa [r] at p
  have dp : 0<d := Real.sqrt_pos.2 sx
  have g11 : g 1 1=b^2+d^2 := by
    have h : d^2=cholS2 g := Real.sq_sqrt sx.le
    change d^2=g 1 1-b^2 at h
    linarith only [h]
  have g12 : g 1 2=b*c+d*e := by unfold d e cholU b c; field_simp [show cholS g≠0 from dp.ne']; ring
  have w : 0<cholW2 g := by
    let y := -e/d
    let x := -(b*y+c)/a
    let v : Tangent := ![x,y,1]
    have Q := pos v (fun h=>by have t := congrFun h 2; norm_num [v] at t)
    unfold v at Q
    rw [eq,g00,g01,g02,g11,g12] at Q
    have E : a^2*x^2+(b^2+d^2)*y^2+g 2 2*1^2+2*(a*b)*x*y+
        2*(a*c)*x*1+2*(b*c+d*e)*y*1=cholW2 g := by
      change _=g 2 2-c^2-e^2
      dsimp [x,y]
      field_simp [ap.ne',dp.ne']
      ring
    rwa [E] at Q
  have g22 : g 2 2=c^2+e^2+(cholW g)^2 := by
    have E := Real.sq_sqrt w.le
    change (cholW g)^2=g 2 2-c^2-e^2 at E
    linarith only [E]
  exact ⟨p00,sx,w,g00,g01,g02,g11,g12,g22⟩

theorem actual_spin_coframe_gram_positive
    (g : SpinRealMatrix) (sym : ∀ i j,g i j=g j i)
    (pos : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic g v) :
    (actualSpinCoframe g).transpose * actualSpinCoframe g=g ∧
      0<(actualSpinCoframe g).det := by
  obtain ⟨p,s,w,g00,g01,g02,g11,g12,g22⟩ := actual_spin_cholesky_coefficients g sym pos
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [actualSpinCoframe,Matrix.mul_apply,Fin.sum_univ_succ,←sym 0 1,←sym 0 2,←sym 1 2,
        g00,g01,g02,g11,g12,g22,pow_two] <;> ring
  · have pp : 0<cholP g := Real.sqrt_pos.2 p
    have sp : 0<cholS g := Real.sqrt_pos.2 s
    have wp : 0<cholW g := Real.sqrt_pos.2 w
    simpa [actualSpinCoframe,Matrix.det_fin_three,mul_assoc] using mul_pos pp (mul_pos sp wp)

#print axioms actual_spin_cholesky_coefficients
#print axioms actual_spin_coframe_gram_positive
end
end EMClassification.Tod3.SpinClifford
