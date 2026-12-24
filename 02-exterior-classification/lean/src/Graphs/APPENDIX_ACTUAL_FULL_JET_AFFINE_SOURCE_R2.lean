import TOD4_GRAPH_APPENDIX_ACTUAL_NONLINEAR_COMMUTED_FULL_JET_R3

/-! The affine source produced by the commuted exact area equation
is a lower-jet expression. It includes the true differentiated G
and the derivative of the principal coefficient and lower flux
when read in non-divergence form. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace Matrix
open EMClassification.Tod3.SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section

namespace ActualGraphFullJetExpr

def commutedAffineSource (F : Ix3→ActualGraphFullJet→ℝ) (G : ActualGraphFullJet→ℝ)
    (I : List Ix3) : ActualGraphFullJetExpr :=
  .add (wordFull G I)
    (.mul (.coeff (fun _=> -1)) (sumThree (fun i=>
      .add (sumThree (fun j=>.mul
        ((.coeff (jetPart (F i) (0,0,endUnitAxis j)) : ActualGraphFullJetExpr).derivative i)
        (.word (j::I))))
        ((lower (F i) I).derivative i))))

theorem commutedAffineSource_order
    (F : Ix3→ActualGraphFullJet→ℝ) (G : ActualGraphFullJet→ℝ) (I : List Ix3) (hI : I≠[]) :
    (commutedAffineSource F G I).order≤I.length+1 := by
  have n : 1≤I.length := by
    cases I with
    | nil => exact (hI rfl).elim
    | cons j J => simp
  apply max_le (wordFull_order G I hI)
  apply max_le
  · change 1≤I.length+1
    omega
  · apply sumThree_order
    intro i
    apply max_le
    · apply sumThree_order
      intro j
      apply max_le
      · apply (derivative_order (.coeff (jetPart (F i) (0,0,endUnitAxis j))) i).trans
        change 1+1≤I.length+1
        omega
      · change I.length+1≤I.length+1
        rfl
    · exact (derivative_order _ i).trans (Nat.add_le_add_right (lower_order (F i) I hI) 1)

theorem commutedAffineSource_smooth
    (F : Ix3→ActualGraphFullJet→ℝ) (G : ActualGraphFullJet→ℝ) (I : List Ix3)
    (O : Set ActualGraphFullJet) (o : IsOpen O)
    (f : ∀ i,ContDiffOn ℝ ∞ (F i) O) (g : ContDiffOn ℝ ∞ G O) :
    (commutedAffineSource F G I).smooth O :=
  ⟨wordFull_smooth G I O o g,contDiffOn_const,
    sumThree_smooth _ O (fun i=>⟨
      sumThree_smooth _ O (fun j=>⟨derivative_smooth _ i O o
        (partial_smooth (F i) (0,0,endUnitAxis j) O o (f i)),trivial⟩),
      derivative_smooth _ i O o (lower_smooth (F i) I O o (f i))⟩)⟩

theorem commutedAffineSource_eval
    (F : Ix3→ActualGraphFullJet→ℝ) (G : ActualGraphFullJet→ℝ) (I : List Ix3) (hI : I≠[])
    (Ω : Opens SpaceModel) (O : Set ActualGraphFullJet) (o : IsOpen O) (u : SpaceModel→ℝ)
    (J : MapsTo (actualGraphFullJetDisplay u) Ω O)
    (uC : ContDiffOn ℝ ((I.length:WithTop ENat)+1) u Ω)
    (f : ∀ i,ContDiffOn ℝ ∞ (F i) O) (g : ContDiffOn ℝ ∞ G O) :
    let A := actualGraphJetLeadingMatrix F (actualGraphFullJetDisplay u)
    let C := fun i=>(lower (F i) I).eval u
    let v := actualGraphIteratedAxisDerivative I u
    EqOn ((commutedAffineSource F G I).eval u)
      (fun x=>actualGraphIteratedAxisDerivative I (G∘actualGraphFullJetDisplay u) x+
        actualGraphAffineSlopeSource A C (fun j=>actualGraphAxisDerivative j v) x) Ω := by
  intro A C v x hx
  have n : 1≤I.length := by
    cases I with
    | nil => exact (hI rfl).elim
    | cons k I => simp
  have t : (2:WithTop ENat)≤(I.length:WithTop ENat)+1 := by
    have e : (1:WithTop ENat)≤(I.length:WithTop ENat) := by exact_mod_cast n
    exact (by norm_num : (2:WithTop ENat)≤1+1).trans (add_le_add_left e _)
  have JC := actualGraph_true_jet_C1_of_original_C2 Ω u (uC.of_le t)
  have P (i j : Ix3) :=
    derivative_eval (.coeff (jetPart (F i) (0,0,endUnitAxis j))) i Ω O o u J I.length n
      n uC JC (partial_smooth (F i) (0,0,endUnitAxis j) O o (f i)) hx
  have Q (i : Ix3) := derivative_eval (lower (F i) I) i Ω O o u J I.length n
    (lower_order (F i) I hI) uC JC (lower_smooth (F i) I O o (f i)) hx
  have readG := wordFull_eval G I hI Ω O o u J uC g hx
  change (wordFull G I).eval u x+(-1)*((sumThree (fun i=>
    .add (sumThree (fun j=>.mul
      ((.coeff (jetPart (F i) (0,0,endUnitAxis j)) : ActualGraphFullJetExpr).derivative i)
      (.word (j::I)))) ((lower (F i) I).derivative i))).eval u x)=_
  rw [readG,sumThree_eval]
  unfold actualGraphAffineSlopeSource
  have R (i : Ix3) :
      ((.add (sumThree (fun j=>.mul
        ((.coeff (jetPart (F i) (0,0,endUnitAxis j)) : ActualGraphFullJetExpr).derivative i)
        (.word (j::I)))) ((lower (F i) I).derivative i)) : ActualGraphFullJetExpr).eval u x=
      (∑ j : Ix3,chartDirectional (endUnitAxis i) (fun y=>A y i j) x*actualGraphAxisDerivative j v x)+
        chartDirectional (endUnitAxis i) (C i) x := by
    change (sumThree (fun j=>.mul
      ((.coeff (jetPart (F i) (0,0,endUnitAxis j)) : ActualGraphFullJetExpr).derivative i)
      (.word (j::I)))).eval u x+((lower (F i) I).derivative i).eval u x=_
    rw [Q i,sumThree_eval]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    change ((.coeff (jetPart (F i) (0,0,endUnitAxis j)) : ActualGraphFullJetExpr).derivative i).eval u x*
      actualGraphAxisDerivative j v x=_
    rw [P i j]
    rfl
  simp_rw [R]
  ring

end ActualGraphFullJetExpr
end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.ActualGraphFullJetExpr.commutedAffineSource_order
#print axioms EMClassification.Tod4.ActualGraphFullJetExpr.commutedAffineSource_eval
