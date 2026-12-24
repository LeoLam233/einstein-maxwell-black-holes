import integration_tod3.StationaryJetPoly
import integration_tod3.StationaryRationalResidual
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! The true spatial derivative of a polynomial-denominator
expression remains a polynomial-denominator expression with the
same D. This is the quotient step needed for the actual ∂Γ jets. -/
namespace EMClassification.Tod3.StationaryTransform
open Polynomial
open scoped Polynomial ContDiff
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

inductive JetRat (E : Type*)
  | poly (p : JetPoly E)
  | denInv
  | add (a b : JetRat E)
  | mul (a b : JetRat E)
  | neg (a : JetRat E)

def JetRat.eval (D : JetPoly E) (x : E) (s : ℝ) : JetRat E→ℝ
  | .poly p=>p.eval x s
  | .denInv=>(D.eval x s)⁻¹
  | .add a b=>a.eval D x s+b.eval D x s
  | .mul a b=>a.eval D x s*b.eval D x s
  | .neg a=>-a.eval D x s

def JetRat.reg (n : ℕ∞ω) (x : E) : JetRat E→Prop
  | .poly p=>p.reg n x
  | .denInv=>True
  | .add a b=>a.reg n x ∧ b.reg n x
  | .mul a b=>a.reg n x ∧ b.reg n x
  | .neg a=>a.reg n x

def JetRat.jet (D : JetPoly E) (v : E) : JetRat E→JetRat E
  | .poly p=>.poly (p.jet v)
  | .denInv=>.neg (.mul (.mul (.poly (D.jet v)) .denInv) .denInv)
  | .add a b=>.add (JetRat.jet D v a) (JetRat.jet D v b)
  | .mul a b=>.add (.mul (JetRat.jet D v a) b) (.mul a (JetRat.jet D v b))
  | .neg a=>.neg (JetRat.jet D v a)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem actual_jetRat_rational (r : JetRat E) (D : JetPoly E) (x : E) :
    OverPolynomial (D.polynomial x) (fun s=>r.eval D x s) := by
  induction r with
  | poly p =>
    exact polynomialOver_congr_entry _ (polynomial_is_over _ (p.polynomial x))
      (fun s _=>(actual_jetPoly_eval_polynomial p x s).symm)
  | denInv =>
    exact polynomialOver_congr_entry _ (polynomialInv_is_over (D.polynomial x))
      (fun s _=>congrArg Inv.inv (actual_jetPoly_eval_polynomial D x s).symm)
  | add a b ha hb => exact polynomialOver_add _ ha hb
  | mul a b ha hb => exact polynomialOver_mul _ ha hb
  | neg a ha => exact polynomialOver_neg _ ha

theorem actual_jetRat_reg_eval (r : JetRat E) (D : JetPoly E) (n : ℕ∞ω) (x : E) (s : ℝ)
    (hr : r.reg n x) (hD : D.reg n x) (D0 : D.eval x s≠0) :
    ContDiffAt ℝ n (fun y=>r.eval D y s) x := by
  induction r with
  | poly p => exact actual_jetPoly_reg_eval p n x s hr
  | denInv => exact (actual_jetPoly_reg_eval D n x s hD).inv D0
  | add a b ha hb => exact (ha hr.1).add (hb hr.2)
  | mul a b ha hb => exact (ha hr.1).mul (hb hr.2)
  | neg a ha => exact (ha hr).neg

theorem actual_jetRat_reg_mono (r : JetRat E) (n m : ℕ∞ω) (x : E)
    (mn : m≤n) (hr : r.reg n x) : r.reg m x := by
  induction r with
  | poly p => exact actual_jetPoly_reg_mono p n m x mn hr
  | denInv => exact True.intro
  | add a b ha hb => exact ⟨ha hr.1,hb hr.2⟩
  | mul a b ha hb => exact ⟨ha hr.1,hb hr.2⟩
  | neg a ha => exact ha hr

theorem actual_jetRat_reg_jet (r : JetRat E) (D : JetPoly E) (n : ℕ∞ω) (x v : E)
    (hr : r.reg (n+1) x) (hD : D.reg (n+1) x) : (r.jet D v).reg n x := by
  induction r with
  | poly p => exact actual_jetPoly_reg_jet p n x v hr
  | denInv => exact ⟨⟨actual_jetPoly_reg_jet D n x v hD,True.intro⟩,True.intro⟩
  | add a b ha hb => exact ⟨ha hr.1,hb hr.2⟩
  | mul a b ha hb =>
    have h1 : n≤n+1 := by simp
    exact ⟨⟨ha hr.1,actual_jetRat_reg_mono b _ _ x h1 hr.2⟩,
      ⟨actual_jetRat_reg_mono a _ _ x h1 hr.1,hb hr.2⟩⟩
  | neg a ha => exact ha hr

theorem actual_jetRat_spatial_derivative (r : JetRat E) (D : JetPoly E)
    (x v : E) (s : ℝ) (hr : r.reg 1 x) (hD : D.reg 1 x) (D0 : D.eval x s≠0) :
    fderiv ℝ (fun y=>r.eval D y s) x v=(r.jet D v).eval D x s := by
  induction r with
  | poly p => exact actual_jetPoly_spatial_derivative p x v s hr
  | denInv =>
    have hf := (actual_jetPoly_reg_eval D 1 x s hD).differentiableAt one_ne_zero
    have hinv := (hasDerivAt_inv D0).comp_hasFDerivAt x hf.hasFDerivAt
    change HasFDerivAt (fun y=>(D.eval y s)⁻¹) _ x at hinv
    change fderiv ℝ (fun y=>(D.eval y s)⁻¹) x v=_
    rw [hinv.fderiv]
    simp only [smul_apply,smul_eq_mul,JetRat.eval,JetRat.jet,
      ← actual_jetPoly_spatial_derivative D x v s hD]
    field_simp
  | add a b ha hb =>
    have hA := (actual_jetRat_reg_eval a D 1 x s hr.1 hD D0).differentiableAt one_ne_zero
    have hB := (actual_jetRat_reg_eval b D 1 x s hr.2 hD D0).differentiableAt one_ne_zero
    have h : HasFDerivAt (fun y=>(JetRat.add a b).eval D y s) _ x :=
      hA.hasFDerivAt.add hB.hasFDerivAt
    rw [h.fderiv]
    change fderiv ℝ (fun y=>a.eval D y s) x v+fderiv ℝ (fun y=>b.eval D y s) x v=_
    rw [ha hr.1,hb hr.2]
    rfl
  | mul a b ha hb =>
    have hA := (actual_jetRat_reg_eval a D 1 x s hr.1 hD D0).differentiableAt one_ne_zero
    have hB := (actual_jetRat_reg_eval b D 1 x s hr.2 hD D0).differentiableAt one_ne_zero
    have h : HasFDerivAt (fun y=>(JetRat.mul a b).eval D y s) _ x :=
      hA.hasFDerivAt.mul hB.hasFDerivAt
    rw [h.fderiv]
    change a.eval D x s*fderiv ℝ (fun y=>b.eval D y s) x v+
      b.eval D x s*fderiv ℝ (fun y=>a.eval D y s) x v=_
    rw [ha hr.1,hb hr.2]
    simp only [JetRat.eval,JetRat.jet]
    ring
  | neg a ha =>
    have hA := (actual_jetRat_reg_eval a D 1 x s hr hD D0).differentiableAt one_ne_zero
    have h : HasFDerivAt (fun y=>(JetRat.neg a).eval D y s) _ x := hA.hasFDerivAt.neg
    rw [h.fderiv]
    change -(fderiv ℝ (fun y=>a.eval D y s) x v)=_
    rw [ha hr]
    rfl

#print axioms actual_jetRat_rational
#print axioms actual_jetRat_reg_jet
#print axioms actual_jetRat_spatial_derivative
end
end EMClassification.Tod3.StationaryTransform

