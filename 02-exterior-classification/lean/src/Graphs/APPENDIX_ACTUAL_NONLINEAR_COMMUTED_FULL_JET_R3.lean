import TOD4_GRAPH_APPENDIX_ACTUAL_NONLINEAR_FULL_JET_DIFF_R3
import TOD4_GRAPH_APPENDIX_ACTUAL_ALL_ORDER_TRUE_JET

/-! The actual commuted principal term is always F_p times the
slope of the very same differentiated height. True lower terms
may be nonlinear in the original first jet and its derivatives,
but their order is no larger than the differentiation word. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace Matrix
open EMClassification.Tod3.SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section

namespace ActualGraphFullJetExpr

def lower (H : ActualGraphFullJet→ℝ) : List Ix3→ActualGraphFullJetExpr
  | []=>.coeff (fun _=>0)
  | [k]=>firstLower k H
  | k::j::I=>
      .add ((lower H (j::I)).derivative k)
        (sumThree (fun l=>.mul ((.coeff (jetPart H (0,0,endUnitAxis l)) : ActualGraphFullJetExpr).derivative k)
          (.word (l::j::I))))

theorem lower_order (H : ActualGraphFullJet→ℝ) (I : List Ix3) (N : I≠[]) :
    (lower H I).order≤I.length := by
  induction I with
  | nil => exact (N rfl).elim
  | cons k I ih =>
    cases I with
    | nil => change max 1 (max 1 1)≤1; decide
    | cons j I =>
      change max ((lower H (j::I)).derivative k).order
        (sumThree (fun l=>.mul ((.coeff (jetPart H (0,0,endUnitAxis l)) : ActualGraphFullJetExpr).derivative k)
          (.word (l::j::I)))).order≤(k::j::I).length
      apply max_le
      · exact ((lower H (j::I)).derivative_order k).trans (Nat.add_le_add_right (ih (by simp)) _)
      · apply sumThree_order
        intro l
        apply max_le
        · exact (((.coeff (jetPart H (0,0,endUnitAxis l)) : ActualGraphFullJetExpr).derivative_order k)).trans
            (by change 1+1≤I.length+1+1; omega)
        · simp [order]

theorem lower_smooth (H : ActualGraphFullJet→ℝ) (I : List Ix3) (O : Set ActualGraphFullJet) (o : IsOpen O)
    (h : ContDiffOn ℝ ∞ H O) : (lower H I).smooth O := by
  induction I with
  | nil => exact contDiffOn_const
  | cons k I ih =>
    cases I with
    | nil =>
      exact ⟨partial_smooth H (endUnitAxis k,0,0) O o h,trivial,partial_smooth H (0,1,0) O o h⟩
    | cons j I =>
      exact ⟨derivative_smooth _ k O o ih,sumThree_smooth _ O (fun l=>
        ⟨derivative_smooth _ k O o (partial_smooth H (0,0,endUnitAxis l) O o h),trivial⟩)⟩

def wordFull (H : ActualGraphFullJet→ℝ) (I : List Ix3) : ActualGraphFullJetExpr :=
  .add (leading H I) (lower H I)

theorem wordFull_order (H : ActualGraphFullJet→ℝ) (I : List Ix3) (N : I≠[]) :
    (wordFull H I).order≤I.length+1 := by
  apply max_le
  · apply sumThree_order
    intro j
    change max 1 (j::I).length≤I.length+1
    simp
  · exact (lower_order H I N).trans (Nat.le_succ _)

theorem wordFull_smooth (H : ActualGraphFullJet→ℝ) (I : List Ix3) (O : Set ActualGraphFullJet) (o : IsOpen O)
    (h : ContDiffOn ℝ ∞ H O) : (wordFull H I).smooth O :=
  ⟨sumThree_smooth _ O (fun l=>⟨partial_smooth H (0,0,endUnitAxis l) O o h,trivial⟩),
    lower_smooth H I O o h⟩

theorem wordFull_reads_affine (H : ActualGraphFullJet→ℝ) (I : List Ix3) (u : SpaceModel→ℝ) (x : SpaceModel) :
    (wordFull H I).eval u x=
      actualGraphOriginalAffineRow (fun y _ j=>jetPart H (0,0,endUnitAxis j) (actualGraphFullJetDisplay u y))
        (fun _=>(lower H I).eval u) (actualGraphIteratedAxisDerivative I u) 0 x := by
  change (leading H I).eval u x+(lower H I).eval u x=_
  rw [leading_eval]
  rfl

set_option maxHeartbeats 2300000 in
theorem wordFull_eval
    (H : ActualGraphFullJet→ℝ) (I : List Ix3) (hI : I≠[])
    (Ω : Opens SpaceModel) (O : Set ActualGraphFullJet) (o : IsOpen O) (u : SpaceModel→ℝ)
    (J : MapsTo (actualGraphFullJetDisplay u) Ω O)
    (uC : ContDiffOn ℝ ((I.length:WithTop ENat)+1) u Ω)
    (h : ContDiffOn ℝ ∞ H O) :
    EqOn ((wordFull H I).eval u) (actualGraphIteratedAxisDerivative I (H∘actualGraphFullJetDisplay u)) Ω := by
  induction I with
  | nil => exact (hI rfl).elim
  | cons k I ih =>
    cases I with
    | nil =>
      intro x hx
      have U : ContDiffAt ℝ 2 u x := by
        apply (uC.contDiffAt (Ω.isOpen.mem_nhds hx)).of_le
        norm_num
      have d := (h.contDiffAt (o.mem_nhds (J hx))).differentiableAt (by simp)
      change (leading H [k]).eval u x+(firstLower k H).eval u x=
        actualGraphAxisDerivative k (H∘actualGraphFullJetDisplay u) x
      rw [leading_eval,actualGraph_true_jet_derivative_reads_same_commuted_top H u x k d U]
      rfl
    | cons b I =>
      let J' := b::I
      have neJ : J'≠[] := by simp [J']
      have len : ((k::J').length:WithTop ENat)+1=(J'.length:WithTop ENat)+2 := by
        (simp [add_assoc]; norm_num)
      change ContDiffOn ℝ (((k::J').length:WithTop ENat)+1) u Ω at uC
      rw [len] at uC
      have old : ContDiffOn ℝ ((J'.length:WithTop ENat)+1) u Ω :=
        uC.of_le (add_le_add_right (by norm_num : (1:WithTop ENat)≤2) _)
      have two : (2:WithTop ENat)≤(J'.length:WithTop ENat)+2 := le_add_of_nonneg_left (by simp)
      have JC : ContDiffOn ℝ 1 (actualGraphFullJetDisplay u) Ω :=
        actualGraph_true_jet_C1_of_original_C2 Ω u (uC.of_le two)
      let A : SpaceModel→Matrix Ix3 Ix3 ℝ := fun y _ j=>
        jetPart H (0,0,endUnitAxis j) (actualGraphFullJetDisplay u y)
      let C : Ix3→SpaceModel→ℝ := fun _=>(lower H J').eval u
      let v := actualGraphIteratedAxisDerivative J' u
      have ac (j : Ix3) : ContDiffOn ℝ 1 (fun y=>A y 0 j) Ω :=
        ((partial_smooth H (0,0,endUnitAxis j) O o h).of_le (by simp)).comp JC J
      have cC : ContDiffOn ℝ 1 (C 0) Ω :=
        (lower H J').eval_regular Ω O J'.length 1 u (lower_order H J' neJ) J old JC (lower_smooth H J' O o h)
      have vC : ContDiffOn ℝ 2 v Ω := actualGraph_original_axis_word_regular Ω J' u 2
        (by simpa only [add_comm] using uC)
      have read := ih neJ old
      intro x hx
      have eq : actualGraphOriginalAffineRow A C v 0=ᶠ[𝓝 x]
          actualGraphIteratedAxisDerivative J' (H∘actualGraphFullJetDisplay u) :=
        (Ω.isOpen.eventually_mem hx).mono (fun y hy=>((wordFull_reads_affine H J' u y).symm.trans (read hy)))
      have E := actualGraph_affine_same_row_derivative A C v x 0 k
        (vC.contDiffAt (Ω.isOpen.mem_nhds hx))
        (fun j=>((ac j).contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by norm_num))
        ((cC.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by norm_num))
      have hC := derivative_eval (lower H J') k Ω O o u J J'.length (by simp [J'])
        (lower_order H J' neJ) old JC (lower_smooth H J' O o h) hx
      have hA (j : Ix3) := derivative_eval (.coeff (jetPart H (0,0,endUnitAxis j))) k Ω O o u J J'.length
        (by simp [J']) (by simp [J',order]) old JC (partial_smooth H (0,0,endUnitAxis j) O o h) hx
      change (leading H (k::J')).eval u x+(lower H (k::J')).eval u x=
        actualGraphAxisDerivative k (actualGraphIteratedAxisDerivative J' (H∘actualGraphFullJetDisplay u)) x
      rw [show actualGraphAxisDerivative k (actualGraphIteratedAxisDerivative J' (H∘actualGraphFullJetDisplay u)) x=
        actualGraphAxisDerivative k (actualGraphOriginalAffineRow A C v 0) x by
          unfold actualGraphAxisDerivative chartDirectional
          rw [eq.fderiv_eq],E,leading_eval]
      have T : (lower H (k::J')).eval u x=
          actualGraphAxisDerivative k (C 0) x+
          ∑ j : Ix3,actualGraphAxisDerivative k (fun y=>A y 0 j) x*actualGraphAxisDerivative j v x := by
        change ((lower H J').derivative k).eval u x+
          (sumThree (fun j=>.mul ((.coeff (jetPart H (0,0,endUnitAxis j)) : ActualGraphFullJetExpr).derivative k)
            (.word (j::J')))).eval u x=_
        rw [sumThree_eval,hC]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        change ((.coeff (jetPart H (0,0,endUnitAxis j)) : ActualGraphFullJetExpr).derivative k).eval u x*
          actualGraphAxisDerivative j v x=_
        rw [hA j]
        rfl
      rw [T]
      rfl

end ActualGraphFullJetExpr
end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.ActualGraphFullJetExpr.lower_order
#print axioms EMClassification.Tod4.ActualGraphFullJetExpr.wordFull_eval
