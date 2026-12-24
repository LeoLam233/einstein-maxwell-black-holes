import TOD4_GRAPH_APPENDIX_ACTUAL_ITERATED_AFFINE_REGULARITY_R3
import TOD4_HORIZON_ACTUAL_RAW_LOWER_HOLDER_R4

/-! A finite exact differential expression for the true
lower rows of the repeatedly differentiated horizon law.
Coefficient functions live on the actual (x,b) chart;
the only spatial jet variables are derivatives of that b. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace
open scoped Topology BigOperators ContDiff
noncomputable section

inductive ActualGraphJetExpression where
  | coeff : (SpaceModel×ℝ→ℝ)→ActualGraphJetExpression
  | word : List Ix3→ActualGraphJetExpression
  | add : ActualGraphJetExpression→ActualGraphJetExpression→ActualGraphJetExpression
  | mul : ActualGraphJetExpression→ActualGraphJetExpression→ActualGraphJetExpression

namespace ActualGraphJetExpression

def eval (u : SpaceModel→ℝ) : ActualGraphJetExpression→SpaceModel→ℝ
  | .coeff a,x=>a (x,u x)
  | .word I,x=>actualGraphIteratedAxisDerivative I u x
  | .add a b,x=>eval u a x+eval u b x
  | .mul a b,x=>eval u a x*eval u b x

def order : ActualGraphJetExpression→ℕ
  | .coeff _=>0
  | .word I=>I.length
  | .add a b | .mul a b=>max a.order b.order

def IsSmooth (O : Set (SpaceModel×ℝ)) : ActualGraphJetExpression→Prop
  | .coeff a=>ContDiffOn ℝ ∞ a O
  | .word _=>True
  | .add a b | .mul a b=>a.IsSmooth O ∧ b.IsSmooth O

def differentiate (k : Ix3) : ActualGraphJetExpression→ActualGraphJetExpression
  | .coeff a => .add (.coeff (fun p=>fderiv ℝ a p (endUnitAxis k,0)))
      (.mul (.word [k]) (.coeff (fun p=>fderiv ℝ a p (0,1))))
  | .word I => .word (k::I)
  | .add a b => .add (differentiate k a) (differentiate k b)
  | .mul a b => .add (.mul (differentiate k a) b) (.mul a (differentiate k b))

theorem differentiate_order (k : Ix3) (E : ActualGraphJetExpression) :
    (E.differentiate k).order≤E.order+1 := by
  induction E with
  | coeff f => simp [differentiate,order]
  | word I => simp [differentiate,order]
  | add a b h₁ h₂ =>
    simp only [differentiate,order,max_le_iff]
    exact ⟨h₁.trans (Nat.add_le_add_right (le_max_left _ _) _),
      h₂.trans (Nat.add_le_add_right (le_max_right _ _) _)⟩
  | mul a b h₁ h₂ =>
    simp only [differentiate,order,max_le_iff]
    have a' : a.order≤max a.order b.order+1 :=
      (le_max_left _ _).trans (Nat.le_succ _)
    have b' : b.order≤max a.order b.order+1 :=
      (le_max_right _ _).trans (Nat.le_succ _)
    exact ⟨⟨h₁.trans (Nat.add_le_add_right (le_max_left _ _) _),b'⟩,
      ⟨a',h₂.trans (Nat.add_le_add_right (le_max_right _ _) _)⟩⟩

theorem differentiate_isSmooth
    (k : Ix3) (E : ActualGraphJetExpression) (O : Set (SpaceModel×ℝ)) (o : IsOpen O)
    (h : E.IsSmooth O) : (E.differentiate k).IsSmooth O := by
  induction E with
  | coeff a =>
    have F := h.fderiv_of_isOpen o (m:=∞) (by simp)
    exact ⟨F.clm_apply contDiffOn_const,True.intro,F.clm_apply contDiffOn_const⟩
  | word I => trivial
  | add a b h₁ h₂ =>
    exact ⟨h₁ h.1,h₂ h.2⟩
  | mul a b h₁ h₂ =>
    exact ⟨⟨h₁ h.1,h.2⟩,⟨h.1,h₂ h.2⟩⟩

theorem eval_differentiableAt_from_words
    (E : ActualGraphJetExpression) (O : Set (SpaceModel×ℝ)) (o : IsOpen O)
    (h : E.IsSmooth O) (u : SpaceModel→ℝ) (x : SpaceModel) (s : (x,u x)∈O)
    (Hu : DifferentiableAt ℝ u x)
    (U : ∀ I : List Ix3,I.length≤E.order→DifferentiableAt ℝ (actualGraphIteratedAxisDerivative I u) x) :
    DifferentiableAt ℝ (E.eval u) x := by
  induction E with
  | coeff a =>
    exact ((h.contDiffAt (o.mem_nhds s)).differentiableAt (by simp)).comp x
      (differentiableAt_id.prodMk Hu)
  | word I => exact U I le_rfl
  | add a b h₁ h₂ =>
    exact (h₁ h.1 (fun I hi=>U I (hi.trans (le_max_left _ _)))).add
      (h₂ h.2 (fun I hi=>U I (hi.trans (le_max_right _ _))))
  | mul a b h₁ h₂ =>
    exact (h₁ h.1 (fun I hi=>U I (hi.trans (le_max_left _ _)))).mul
      (h₂ h.2 (fun I hi=>U I (hi.trans (le_max_right _ _))))

set_option maxHeartbeats 950000 in
theorem eval_differentiate
    (E : ActualGraphJetExpression) (k : Ix3) (O : Set (SpaceModel×ℝ)) (o : IsOpen O)
    (h : E.IsSmooth O) (u : SpaceModel→ℝ) (x : SpaceModel) (s : (x,u x)∈O)
    (Hu : DifferentiableAt ℝ u x)
    (U : ∀ I : List Ix3,I.length≤E.order→DifferentiableAt ℝ (actualGraphIteratedAxisDerivative I u) x) :
    actualGraphAxisDerivative k (E.eval u) x=(E.differentiate k).eval u x := by
  induction E with
  | coeff a =>
    exact actualGraph_actual_coefficient_derivative_along_graph a u x k
      ((h.contDiffAt (o.mem_nhds s)).differentiableAt (by simp)) Hu
  | word I => rfl
  | add a b h₁ h₂ =>
    have A (I : List Ix3) (H : I.length≤a.order) := U I (H.trans (le_max_left a.order b.order))
    have B (I : List Ix3) (H : I.length≤b.order) := U I (H.trans (le_max_right a.order b.order))
    have dA := a.eval_differentiableAt_from_words O o h.1 u x s Hu A
    have dB := b.eval_differentiableAt_from_words O o h.2 u x s Hu B
    change fderiv ℝ (a.eval u+b.eval u) x (endUnitAxis k)=_
    rw [fderiv_add dA dB,_root_.add_apply]
    change actualGraphAxisDerivative k (a.eval u) x+actualGraphAxisDerivative k (b.eval u) x=_
    rw [h₁ h.1 A,h₂ h.2 B]
    rfl
  | mul a b h₁ h₂ =>
    have A (I : List Ix3) (H : I.length≤a.order) := U I (H.trans (le_max_left a.order b.order))
    have B (I : List Ix3) (H : I.length≤b.order) := U I (H.trans (le_max_right a.order b.order))
    have dA := a.eval_differentiableAt_from_words O o h.1 u x s Hu A
    have dB := b.eval_differentiableAt_from_words O o h.2 u x s Hu B
    change fderiv ℝ (a.eval u*b.eval u) x (endUnitAxis k)=_
    rw [fderiv_mul dA dB,_root_.add_apply,_root_.smul_apply,
      _root_.smul_apply,smul_eq_mul,smul_eq_mul]
    change a.eval u x*actualGraphAxisDerivative k (b.eval u) x+
      b.eval u x*actualGraphAxisDerivative k (a.eval u) x=_
    rw [h₁ h.1 A,h₂ h.2 B]
    change _=(a.differentiate k).eval u x*b.eval u x+a.eval u x*(b.differentiate k).eval u x
    ring

end ActualGraphJetExpression
end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.ActualGraphJetExpression.differentiate_order
#print axioms EMClassification.Tod4.ActualGraphJetExpression.differentiate_isSmooth
#print axioms EMClassification.Tod4.ActualGraphJetExpression.eval_differentiableAt_from_words
#print axioms EMClassification.Tod4.ActualGraphJetExpression.eval_differentiate