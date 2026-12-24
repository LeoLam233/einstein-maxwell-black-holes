import integration_tod3.StationaryPolynomialContinue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! Spatial coefficient jets in rational angle expressions.
A polynomial is built from smooth, actual chart coefficients and
one real parameter. Formal spatial differentiation commutes with
evaluation by the true Fréchet product rule. -/
namespace EMClassification.Tod3.StationaryTransform
open Polynomial
open scoped Polynomial ContDiff
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

inductive JetPoly (E : Type*)
  | chart (f : E→ℝ)
  | parameter
  | add (a b : JetPoly E)
  | mul (a b : JetPoly E)
  | neg (a : JetPoly E)

def JetPoly.eval (x : E) (s : ℝ) : JetPoly E→ℝ
  | .chart f=>f x
  | .parameter=>s
  | .add a b=>a.eval x s+b.eval x s
  | .mul a b=>a.eval x s*b.eval x s
  | .neg a=>-a.eval x s

def JetPoly.polynomial (x : E) : JetPoly E→ℝ[X]
  | .chart f=>Polynomial.C (f x)
  | .parameter=>Polynomial.X
  | .add a b=>a.polynomial x+b.polynomial x
  | .mul a b=>a.polynomial x*b.polynomial x
  | .neg a=>-a.polynomial x

def JetPoly.reg (n : ℕ∞ω) (x : E) : JetPoly E→Prop
  | .chart f=>ContDiffAt ℝ n f x
  | .parameter=>True
  | .add a b=>a.reg n x ∧ b.reg n x
  | .mul a b=>a.reg n x ∧ b.reg n x
  | .neg a=>a.reg n x

def JetPoly.jet (v : E) : JetPoly E→JetPoly E
  | .chart f=>.chart (fun x=>fderiv ℝ f x v)
  | .parameter=>.chart (fun _=>0)
  | .add a b=>.add (JetPoly.jet v a) (JetPoly.jet v b)
  | .mul a b=>.add (.mul (JetPoly.jet v a) b) (.mul a (JetPoly.jet v b))
  | .neg a=>.neg (JetPoly.jet v a)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem actual_jetPoly_eval_polynomial (p : JetPoly E) (x : E) (s : ℝ) :
    p.eval x s=(p.polynomial x).eval s := by
  induction p with
  | chart f => simp only [JetPoly.eval,JetPoly.polynomial,Polynomial.eval_C]
  | parameter => simp only [JetPoly.eval,JetPoly.polynomial,Polynomial.eval_X]
  | add a b ha hb => rw [JetPoly.eval,JetPoly.polynomial,Polynomial.eval_add,ha,hb]
  | mul a b ha hb => rw [JetPoly.eval,JetPoly.polynomial,Polynomial.eval_mul,ha,hb]
  | neg a ha => rw [JetPoly.eval,JetPoly.polynomial,Polynomial.eval_neg,ha]

theorem actual_jetPoly_reg_eval (p : JetPoly E) (n : ℕ∞ω) (x : E) (s : ℝ)
    (hp : p.reg n x) : ContDiffAt ℝ n (fun y=>p.eval y s) x := by
  induction p with
  | chart f => exact hp
  | parameter => exact contDiffAt_const
  | add a b ha hb => exact (ha hp.1).add (hb hp.2)
  | mul a b ha hb => exact (ha hp.1).mul (hb hp.2)
  | neg a ha => exact (ha hp).neg

theorem actual_jetPoly_reg_mono (p : JetPoly E) (n m : ℕ∞ω) (x : E)
    (mn : m≤n) (hp : p.reg n x) : p.reg m x := by
  induction p with
  | chart f =>
    have H : ContDiffAt ℝ n f x := hp
    exact H.of_le mn
  | parameter => exact trivial
  | add a b ha hb => exact ⟨ha hp.1,hb hp.2⟩
  | mul a b ha hb => exact ⟨ha hp.1,hb hp.2⟩
  | neg a ha => exact ha hp

theorem actual_jetPoly_reg_jet (p : JetPoly E) (n : ℕ∞ω) (x v : E)
    (hp : p.reg (n+1) x) : (p.jet v).reg n x := by
  induction p with
  | chart f =>
    have H : ContDiffAt ℝ (n+1) f x := hp
    have Hd : ContDiffAt ℝ n (fderiv ℝ f) x := H.fderiv_right (m:=n) (by rfl)
    exact (ContinuousLinearMap.apply ℝ ℝ v).contDiff.contDiffAt.comp x Hd
  | parameter => exact contDiffAt_const
  | add a b ha hb => exact ⟨ha hp.1,hb hp.2⟩
  | mul a b ha hb =>
    have h1 : n≤n+1 := by simp
    exact ⟨⟨ha hp.1,actual_jetPoly_reg_mono b _ _ x h1 hp.2⟩,
      ⟨actual_jetPoly_reg_mono a _ _ x h1 hp.1,hb hp.2⟩⟩
  | neg a ha => exact ha hp

theorem actual_jetPoly_spatial_derivative (p : JetPoly E) (x v : E) (s : ℝ)
    (hp : p.reg 1 x) :
    fderiv ℝ (fun y=>p.eval y s) x v=(p.jet v).eval x s := by
  induction p with
  | chart f => rfl
  | parameter => simp [JetPoly.eval,JetPoly.jet]
  | add a b ha hb =>
    have hA := (actual_jetPoly_reg_eval a 1 x s hp.1).differentiableAt one_ne_zero
    have hB := (actual_jetPoly_reg_eval b 1 x s hp.2).differentiableAt one_ne_zero
    have h : HasFDerivAt (fun y=>(JetPoly.add a b).eval y s) _ x :=
      hA.hasFDerivAt.add hB.hasFDerivAt
    rw [h.fderiv]
    change fderiv ℝ (fun y=>a.eval y s) x v+fderiv ℝ (fun y=>b.eval y s) x v=_
    rw [ha hp.1,hb hp.2]
    rfl
  | mul a b ha hb =>
    have hA := (actual_jetPoly_reg_eval a 1 x s hp.1).differentiableAt one_ne_zero
    have hB := (actual_jetPoly_reg_eval b 1 x s hp.2).differentiableAt one_ne_zero
    have h : HasFDerivAt (fun y=>(JetPoly.mul a b).eval y s) _ x :=
      hA.hasFDerivAt.mul hB.hasFDerivAt
    rw [h.fderiv]
    change a.eval x s*fderiv ℝ (fun y=>b.eval y s) x v+
      b.eval x s*fderiv ℝ (fun y=>a.eval y s) x v=_
    rw [ha hp.1,hb hp.2]
    simp only [JetPoly.eval,JetPoly.jet]
    ring
  | neg a ha =>
    have hA := (actual_jetPoly_reg_eval a 1 x s hp).differentiableAt one_ne_zero
    have h : HasFDerivAt (fun y=>(JetPoly.neg a).eval y s) _ x := hA.hasFDerivAt.neg
    rw [h.fderiv]
    change -(fderiv ℝ (fun y=>a.eval y s) x v)=_
    rw [ha hp]
    rfl

#print axioms actual_jetPoly_eval_polynomial
#print axioms actual_jetPoly_reg_jet
#print axioms actual_jetPoly_spatial_derivative
end
end EMClassification.Tod3.StationaryTransform

