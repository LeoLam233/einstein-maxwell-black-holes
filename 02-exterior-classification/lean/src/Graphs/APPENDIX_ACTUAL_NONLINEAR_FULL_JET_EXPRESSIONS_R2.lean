import TOD4_GRAPH_APPENDIX_ACTUAL_NONLINEAR_FIRST_WORD_LAW
import TOD4_GRAPH_APPENDIX_ACTUAL_QUASILINEAR_HOLDER_SOURCE_R2
import TOD4_GRAPH_APPENDIX_ACTUAL_JET_EXPRESSION_HOLDER_R6

/-! Lower terms in the true quasilinear jet need a larger
syntax than the affine-in-slope horizon case: coefficients
may be smooth functions of the full original first jet. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace Matrix
open scoped Topology ContDiff BigOperators
noncomputable section

inductive ActualGraphFullJetExpr where
  | coeff : (ActualGraphFullJet→ℝ)→ActualGraphFullJetExpr
  | word : List Ix3→ActualGraphFullJetExpr
  | add : ActualGraphFullJetExpr→ActualGraphFullJetExpr→ActualGraphFullJetExpr
  | mul : ActualGraphFullJetExpr→ActualGraphFullJetExpr→ActualGraphFullJetExpr

namespace ActualGraphFullJetExpr

def order : ActualGraphFullJetExpr→ℕ
  | .coeff _=>1
  | .word I=>I.length
  | .add a b=>max a.order b.order
  | .mul a b=>max a.order b.order

def eval (u : SpaceModel→ℝ) : ActualGraphFullJetExpr→SpaceModel→ℝ
  | .coeff H=>H∘actualGraphFullJetDisplay u
  | .word I=>actualGraphIteratedAxisDerivative I u
  | .add a b=>fun x=>eval u a x+eval u b x
  | .mul a b=>fun x=>eval u a x*eval u b x

def smooth (O : Set ActualGraphFullJet) : ActualGraphFullJetExpr→Prop
  | .coeff H=>ContDiffOn ℝ ∞ H O
  | .word _=>True
  | .add a b=>smooth O a ∧ smooth O b
  | .mul a b=>smooth O a ∧ smooth O b

def sumThree (f : Ix3→ActualGraphFullJetExpr) : ActualGraphFullJetExpr :=
  .add (f 0) (.add (f 1) (f 2))

theorem sumThree_order (f : Ix3→ActualGraphFullJetExpr) (n : ℕ)
    (h : ∀ i,(f i).order≤n) : (sumThree f).order≤n :=
  max_le (h 0) (max_le (h 1) (h 2))

theorem sumThree_smooth (f : Ix3→ActualGraphFullJetExpr) (O : Set ActualGraphFullJet)
    (h : ∀ i,(f i).smooth O) : (sumThree f).smooth O :=
  ⟨h 0,h 1,h 2⟩

theorem sumThree_eval (f : Ix3→ActualGraphFullJetExpr) (u : SpaceModel→ℝ) (x : SpaceModel) :
    (sumThree f).eval u x=∑ i : Ix3,(f i).eval u x := by
  rw [Fin.sum_univ_three]
  change (f 0).eval u x+((f 1).eval u x+(f 2).eval u x)=_
  ring

theorem eval_regular
    (E : ActualGraphFullJetExpr) (Ω : Opens SpaceModel) (O : Set ActualGraphFullJet)
    (m n : ℕ) (u : SpaceModel→ℝ) (e : E.order≤m) (J : MapsTo (actualGraphFullJetDisplay u) Ω O)
    (uD : ContDiffOn ℝ ((m:WithTop ENat)+n) u Ω)
    (jD : ContDiffOn ℝ (n:WithTop ENat) (actualGraphFullJetDisplay u) Ω)
    (eS : E.smooth O) :
    ContDiffOn ℝ (n:WithTop ENat) (E.eval u) Ω := by
  induction E with
  | coeff H => exact (eS.of_le (by simp)).comp jD J
  | word I =>
    have z : (I.length:WithTop ENat)≤(m:WithTop ENat) := by exact_mod_cast e
    exact actualGraph_original_axis_word_regular Ω I u n
      (uD.of_le (by simpa only [add_comm] using add_le_add_right z (n:WithTop ENat)))
  | add a b ha hb =>
    exact (ha ((le_max_left _ _).trans e) eS.1).add (hb ((le_max_right _ _).trans e) eS.2)
  | mul a b ha hb =>
    exact (ha ((le_max_left _ _).trans e) eS.1).mul (hb ((le_max_right _ _).trans e) eS.2)

theorem eval_Holder
    (E : ActualGraphFullJetExpr) (O K : Set ActualGraphFullJet) (o : IsOpen O)
    (k : IsCompact K) (cv : Convex ℝ K) (s : K⊆O) (eS : E.smooth O)
    (U : Set SpaceModel) (u : SpaceModel→ℝ) (α L : ℝ) (_α₀ : 0<α) (_α₁ : α≤1) (L₀ : 0≤L)
    (J : MapsTo (actualGraphFullJetDisplay u) U K)
    (JH : ∀ x∈U,∀ y∈U,
      ‖actualGraphFullJetDisplay u x-actualGraphFullJetDisplay u y‖≤L*‖x-y‖^α)
    (H : ∀ I : List Ix3,I.length≤E.order→∃ C≥0,
      ActualGraphLocalScalarHolderBound U α C (actualGraphIteratedAxisDerivative I u)) :
    ∃ C≥0,ActualGraphLocalScalarHolderBound U α C (E.eval u) := by
  induction E with
  | coeff a =>
    exact actualGraph_Holder_smooth_outer_on_actual_jet U K k cv _ a
      (fun x hx=>(eS.contDiffAt (o.mem_nhds (s hx))).of_le (by simp)) α L L₀ J JH
  | word I => exact H I le_rfl
  | add a b ha hb =>
    obtain ⟨A,An,P⟩ := ha eS.1 (fun I hi=>H I (hi.trans (le_max_left _ _)))
    obtain ⟨B,Bn,Q⟩ := hb eS.2 (fun I hi=>H I (hi.trans (le_max_right _ _)))
    exact ⟨A+B,add_nonneg An Bn,actualGraph_Holder_local_add U α A B _ _ P Q⟩
  | mul a b ha hb =>
    obtain ⟨A,An,P⟩ := ha eS.1 (fun I hi=>H I (hi.trans (le_max_left _ _)))
    obtain ⟨B,Bn,Q⟩ := hb eS.2 (fun I hi=>H I (hi.trans (le_max_right _ _)))
    exact ⟨2*A*B,by positivity,actualGraph_local_scalar_Holder_product U α A B An Bn _ _ P Q⟩

end ActualGraphFullJetExpr
end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.ActualGraphFullJetExpr.eval_regular
#print axioms EMClassification.Tod4.ActualGraphFullJetExpr.eval_Holder
