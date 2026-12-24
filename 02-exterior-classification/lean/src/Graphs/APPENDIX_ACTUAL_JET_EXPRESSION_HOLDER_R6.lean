import TOD4_GRAPH_APPENDIX_ACTUAL_JET_EXPRESSION_R6

/-! Finite expressions from the genuine top jets preserve
Hölder regularity on the same graph. Finite sums and products
carry supremum bounds as well as their seminorms. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace
open scoped Topology BigOperators ContDiff
noncomputable section

namespace ActualGraphJetExpression

theorem eval_local_Holder
    (E : ActualGraphJetExpression) (O K : Set (SpaceModel×ℝ))
    (o : IsOpen O) (k : IsCompact K) (cv : Convex ℝ K) (s : K⊆O)
    (SM : E.IsSmooth O)
    (U : Set SpaceModel) (u : SpaceModel→ℝ) (α L : ℝ)
    (α₀ : 0<α) (α₁ : α≤1) (L₀ : 0≤L)
    (f : MapsTo (fun x=>(x,u x)) U K)
    (diam : ∀ x∈U,∀ y∈U,‖x-y‖≤1)
    (uL : ∀ x∈U,∀ y∈U,‖(x,u x)-(y,u y)‖≤L*‖x-y‖)
    (H : ∀ I : List Ix3,I.length≤E.order→∃ C≥0,
      ActualGraphLocalScalarHolderBound U α C (actualGraphIteratedAxisDerivative I u)) :
    ∃ C≥0,ActualGraphLocalScalarHolderBound U α C (E.eval u) := by
  induction E with
  | coeff a =>
    change ContDiffOn ℝ ∞ a O at SM
    exact actualGraph_Holder_coefficient_from_smooth_actual_range U K k cv (fun x=>(x,u x)) a
      (fun x hx=>(SM.contDiffAt (o.mem_nhds (s hx))).of_le (by simp)) α L α₀ α₁ L₀ f diam uL
  | word I => exact H I le_rfl
  | add a b ha hb =>
    obtain ⟨A,An,P⟩ := ha SM.1 (fun I hi=>H I (hi.trans (le_max_left _ _)))
    obtain ⟨B,Bn,Q⟩ := hb SM.2 (fun I hi=>H I (hi.trans (le_max_right _ _)))
    exact ⟨A+B,add_nonneg An Bn,actualGraph_Holder_local_add U α A B _ _ P Q⟩
  | mul a b ha hb =>
    obtain ⟨A,An,P⟩ := ha SM.1 (fun I hi=>H I (hi.trans (le_max_left _ _)))
    obtain ⟨B,Bn,Q⟩ := hb SM.2 (fun I hi=>H I (hi.trans (le_max_right _ _)))
    exact ⟨2*A*B,by positivity,actualGraph_local_scalar_Holder_product U α A B An Bn _ _ P Q⟩

def sumList {ι : Type*} (f : ι→ActualGraphJetExpression) (l : List ι) : ActualGraphJetExpression :=
  l.foldr (fun i a=>.add (f i) a) (.coeff (fun _=>0))

theorem sumList_order {ι : Type*} (f : ι→ActualGraphJetExpression) (l : List ι) (n : ℕ)
    (h : ∀ i∈l,(f i).order≤n) : (sumList f l).order≤n := by
  induction l with
  | nil => simp [sumList,order]
  | cons i l ih =>
    exact max_le (h i List.mem_cons_self)
      (ih (fun j hj=>h j (List.mem_cons_of_mem i hj)))

theorem sumList_isSmooth {ι : Type*} (f : ι→ActualGraphJetExpression) (l : List ι)
    (O : Set (SpaceModel×ℝ)) (h : ∀ i∈l,(f i).IsSmooth O) : (sumList f l).IsSmooth O := by
  induction l with
  | nil => exact contDiffOn_const
  | cons i l ih =>
    exact ⟨h i List.mem_cons_self,ih (fun j hj=>h j (List.mem_cons_of_mem i hj))⟩

theorem eval_sumList {ι : Type*} (f : ι→ActualGraphJetExpression) (l : List ι)
    (u : SpaceModel→ℝ) (x : SpaceModel) :
    (sumList f l).eval u x=(l.map (fun i=>(f i).eval u x)).sum := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change (f i).eval u x+(sumList f l).eval u x=_
    rw [ih,List.map_cons,List.sum_cons]

def sumThree (f : Ix3→ActualGraphJetExpression) : ActualGraphJetExpression :=
  .add (f 0) (.add (f 1) (f 2))

theorem sumThree_order (f : Ix3→ActualGraphJetExpression) (n : ℕ)
    (h : ∀ i,(f i).order≤n) : (sumThree f).order≤n := by
  exact max_le (h 0) (max_le (h 1) (h 2))

theorem sumThree_isSmooth (f : Ix3→ActualGraphJetExpression)
    (O : Set (SpaceModel×ℝ)) (h : ∀ i,(f i).IsSmooth O) : (sumThree f).IsSmooth O :=
  ⟨h 0,h 1,h 2⟩

theorem eval_sumThree (f : Ix3→ActualGraphJetExpression) (u : SpaceModel→ℝ) (x : SpaceModel) :
    (sumThree f).eval u x=∑ i : Ix3,(f i).eval u x := by
  rw [Fin.sum_univ_three]
  change (f 0).eval u x+((f 1).eval u x+(f 2).eval u x)=_
  ring

end ActualGraphJetExpression
end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.ActualGraphJetExpression.eval_local_Holder
#print axioms EMClassification.Tod4.ActualGraphJetExpression.sumList_order
#print axioms EMClassification.Tod4.ActualGraphJetExpression.sumList_isSmooth
#print axioms EMClassification.Tod4.ActualGraphJetExpression.eval_sumList
#print axioms EMClassification.Tod4.ActualGraphJetExpression.sumThree_order
#print axioms EMClassification.Tod4.ActualGraphJetExpression.sumThree_isSmooth
#print axioms EMClassification.Tod4.ActualGraphJetExpression.eval_sumThree