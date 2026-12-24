import TOD4_GRAPH_APPENDIX_ACTUAL_NONLINEAR_FULL_JET_EXPRESSIONS_R2

/-! Formal differentiation of the lower full-jet expressions,
interpreted as the actual ordinary derivative of the same local
solution. Coefficients depending on the slope pay exactly one
ordinary second derivative even in the first step. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace Matrix
open EMClassification.Tod3.SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section

namespace ActualGraphFullJetExpr

def jetPart (H : ActualGraphFullJet→ℝ) (e : ActualGraphFullJet) : ActualGraphFullJet→ℝ :=
  fun a=>fderiv ℝ H a e

theorem partial_smooth (H : ActualGraphFullJet→ℝ) (e : ActualGraphFullJet)
    (O : Set ActualGraphFullJet) (o : IsOpen O) (h : ContDiffOn ℝ ∞ H O) :
    ContDiffOn ℝ ∞ (jetPart H e) O :=
  (h.fderiv_of_isOpen o (m:=∞) (by simp)).clm_apply contDiffOn_const

def firstLower (k : Ix3) (H : ActualGraphFullJet→ℝ) : ActualGraphFullJetExpr :=
  .add (.coeff (jetPart H (endUnitAxis k,0,0)))
    (.mul (.word [k]) (.coeff (jetPart H (0,1,0))))

def leading (H : ActualGraphFullJet→ℝ) (I : List Ix3) : ActualGraphFullJetExpr :=
  sumThree (fun j=>.mul (.coeff (jetPart H (0,0,endUnitAxis j))) (.word (j::I)))

def derivative (k : Ix3) : ActualGraphFullJetExpr→ActualGraphFullJetExpr
  | .coeff H=>.add (leading H [k]) (firstLower k H)
  | .word I=>.word (k::I)
  | .add a b=>.add (a.derivative k) (b.derivative k)
  | .mul a b=>.add (.mul (a.derivative k) b) (.mul a (b.derivative k))

theorem derivative_order (E : ActualGraphFullJetExpr) (k : Ix3) :
    (E.derivative k).order≤E.order+1 := by
  induction E with
  | coeff H =>
    change max (leading H [k]).order (firstLower k H).order≤2
    exact max_le (sumThree_order _ 2 (by intro j; change max 1 2≤2; decide)) (by change max 1 (max 1 1)≤2; decide)
  | word I => simp [derivative,order]
  | add a b ha hb =>
    exact max_le (ha.trans (Nat.add_le_add_right (le_max_left _ _) _))
      (hb.trans (Nat.add_le_add_right (le_max_right _ _) _))
  | mul a b ha hb =>
    have a₁ := Nat.add_le_add_right (le_max_left a.order b.order) 1
    have b₁ := Nat.add_le_add_right (le_max_right a.order b.order) 1
    exact max_le (max_le (ha.trans a₁) ((le_max_right _ _).trans (Nat.le_succ _)))
      (max_le ((le_max_left _ _).trans (Nat.le_succ _)) (hb.trans b₁))

theorem derivative_smooth (E : ActualGraphFullJetExpr) (k : Ix3)
    (O : Set ActualGraphFullJet) (o : IsOpen O) (h : E.smooth O) :
    (E.derivative k).smooth O := by
  induction E with
  | coeff H =>
    exact ⟨sumThree_smooth _ O (fun j=>⟨partial_smooth H (0,0,endUnitAxis j) O o h,trivial⟩),
      partial_smooth H (endUnitAxis k,0,0) O o h,
      trivial,partial_smooth H (0,1,0) O o h⟩
  | word _ => trivial
  | add a b ha hb => exact ⟨ha h.1,hb h.2⟩
  | mul a b ha hb => exact ⟨⟨ha h.1,h.2⟩,⟨h.1,hb h.2⟩⟩

theorem leading_eval (H : ActualGraphFullJet→ℝ) (u : SpaceModel→ℝ) (I : List Ix3) (x : SpaceModel) :
    (leading H I).eval u x=
      ∑ j : Ix3,fderiv ℝ H (actualGraphFullJetDisplay u x) (0,0,endUnitAxis j)*
        actualGraphAxisDerivative j (actualGraphIteratedAxisDerivative I u) x := by
  rw [leading,sumThree_eval]
  rfl

set_option maxHeartbeats 1500000 in
theorem derivative_eval
    (E : ActualGraphFullJetExpr) (k : Ix3)
    (Ω : Opens SpaceModel) (O : Set ActualGraphFullJet) (o : IsOpen O) (u : SpaceModel→ℝ)
    (J : MapsTo (actualGraphFullJetDisplay u) Ω O)
    (m : ℕ) (m₁ : 1≤m) (order : E.order≤m)
    (uC : ContDiffOn ℝ ((m:WithTop ENat)+1) u Ω)
    (jC : ContDiffOn ℝ 1 (actualGraphFullJetDisplay u) Ω)
    (eS : E.smooth O) :
    EqOn ((E.derivative k).eval u) (actualGraphAxisDerivative k (E.eval u)) Ω := by
  have h2 : (2:WithTop ENat)≤(m:WithTop ENat)+1 := by
    have e : (1:WithTop ENat)≤(m:WithTop ENat) := by exact_mod_cast m₁
    exact (by norm_num : (2:WithTop ENat)≤1+1).trans (add_le_add_left e 1)
  induction E with
  | coeff H =>
    intro x hx
    have dH : DifferentiableAt ℝ H (actualGraphFullJetDisplay u x) :=
      (eS.contDiffAt (o.mem_nhds (J hx))).differentiableAt (by simp)
    have u2 := (uC.of_le h2).contDiffAt (Ω.isOpen.mem_nhds hx)
    change (leading H [k]).eval u x+(firstLower k H).eval u x=
      actualGraphAxisDerivative k (H∘actualGraphFullJetDisplay u) x
    rw [leading_eval,actualGraph_true_jet_derivative_reads_same_commuted_top H u x k dH u2]
    rfl
  | word I =>
    exact fun _ _=>rfl
  | add a b ha hb =>
    have l : a.order≤m := (le_max_left _ _).trans order
    have r : b.order≤m := (le_max_right _ _).trans order
    have A := a.eval_regular Ω O m 1 u l J uC jC eS.1
    have B := b.eval_regular Ω O m 1 u r J uC jC eS.2
    intro x hx
    have da := (A.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by simp)
    have db := (B.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by simp)
    change (a.derivative k).eval u x+(b.derivative k).eval u x=
      (fderiv ℝ (a.eval u+b.eval u) x) (endUnitAxis k)
    rw [fderiv_add da db,_root_.add_apply,ha l eS.1 hx,hb r eS.2 hx]
    rfl
  | mul a b ha hb =>
    have l : a.order≤m := (le_max_left _ _).trans order
    have r : b.order≤m := (le_max_right _ _).trans order
    have A := a.eval_regular Ω O m 1 u l J uC jC eS.1
    have B := b.eval_regular Ω O m 1 u r J uC jC eS.2
    intro x hx
    have da := (A.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by simp)
    have db := (B.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by simp)
    change (a.derivative k).eval u x*b.eval u x+a.eval u x*(b.derivative k).eval u x=
      (fderiv ℝ (a.eval u*b.eval u) x) (endUnitAxis k)
    rw [fderiv_mul da db,_root_.add_apply,_root_.smul_apply,_root_.smul_apply,smul_eq_mul,smul_eq_mul,
      ha l eS.1 hx,hb r eS.2 hx]
    unfold actualGraphAxisDerivative chartDirectional
    ring

end ActualGraphFullJetExpr
end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.ActualGraphFullJetExpr.derivative_order
#print axioms EMClassification.Tod4.ActualGraphFullJetExpr.derivative_eval
