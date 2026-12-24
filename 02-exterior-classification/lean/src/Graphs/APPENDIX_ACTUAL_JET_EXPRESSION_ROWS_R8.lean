import TOD4_GRAPH_APPENDIX_ACTUAL_JET_EXPRESSION_HOLDER_R6

/-! Concrete finite lower expressions for each actual
differentiated affine row. The nondivergence source of an
order-m derivative has jet order at most m+1, never m+2. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace
open scoped Topology BigOperators ContDiff
noncomputable section
namespace ActualGraphJetExpression

def actualAffineLowerExpression
    (A : Ix3→Ix3→SpaceModel×ℝ→ℝ) (C : Ix3→SpaceModel×ℝ→ℝ) :
    List Ix3→Ix3→ActualGraphJetExpression
  | [],i=>.coeff (C i)
  | k::I,i=>.add ((actualAffineLowerExpression A C I i).differentiate k)
    (sumThree (fun j=>.mul ((coeff (A i j)).differentiate k) (.word (j::I))))

def actualAffineSourceExpression
    (A : Ix3→Ix3→SpaceModel×ℝ→ℝ) (C : Ix3→SpaceModel×ℝ→ℝ)
    (I : List Ix3) : ActualGraphJetExpression :=
  .mul (.coeff (fun _=>-1)) (sumThree (fun i=>actualAffineLowerExpression A C (i::I) i))

theorem actual_lower_expression_order
    (A : Ix3→Ix3→SpaceModel×ℝ→ℝ) (C : Ix3→SpaceModel×ℝ→ℝ) (I : List Ix3) (i : Ix3) :
    (actualAffineLowerExpression A C I i).order≤I.length := by
  induction I with
  | nil => simp [actualAffineLowerExpression,order]
  | cons k I ih =>
    change max ((actualAffineLowerExpression A C I i).differentiate k).order
      (sumThree (fun j=>.mul ((coeff (A i j)).differentiate k) (.word (j::I)))).order≤I.length+1
    refine max_le ((differentiate_order k _).trans (Nat.add_le_add_right ih _)) (sumThree_order _ _ ?_)
    intro j
    change max ((coeff (A i j) : ActualGraphJetExpression).differentiate k).order (I.length+1)≤I.length+1
    exact max_le ((differentiate_order k _).trans (Nat.succ_le_succ (Nat.zero_le _))) le_rfl

theorem actual_lower_expression_isSmooth
    (A : Ix3→Ix3→SpaceModel×ℝ→ℝ) (C : Ix3→SpaceModel×ℝ→ℝ)
    (O : Set (SpaceModel×ℝ)) (o : IsOpen O)
    (a : ∀ i j,ContDiffOn ℝ ∞ (A i j) O) (c : ∀ i,ContDiffOn ℝ ∞ (C i) O)
    (I : List Ix3) (i : Ix3) : (actualAffineLowerExpression A C I i).IsSmooth O := by
  induction I with
  | nil => exact c i
  | cons k I ih =>
    exact ⟨differentiate_isSmooth k _ O o ih,
      sumThree_isSmooth _ O (fun j=>⟨differentiate_isSmooth k (coeff (A i j)) O o (a i j),True.intro⟩)⟩

theorem actual_source_expression_order
    (A : Ix3→Ix3→SpaceModel×ℝ→ℝ) (C : Ix3→SpaceModel×ℝ→ℝ) (I : List Ix3) :
    (actualAffineSourceExpression A C I).order≤I.length+1 :=
  max_le (Nat.zero_le _) (sumThree_order _ _ (fun i=>actual_lower_expression_order A C (i::I) i))

theorem actual_source_expression_isSmooth
    (A : Ix3→Ix3→SpaceModel×ℝ→ℝ) (C : Ix3→SpaceModel×ℝ→ℝ) (I : List Ix3)
    (O : Set (SpaceModel×ℝ)) (o : IsOpen O)
    (a : ∀ i j,ContDiffOn ℝ ∞ (A i j) O) (c : ∀ i,ContDiffOn ℝ ∞ (C i) O) :
    (actualAffineSourceExpression A C I).IsSmooth O :=
  ⟨contDiffOn_const,sumThree_isSmooth _ O (fun i=>actual_lower_expression_isSmooth A C O o a c (i::I) i)⟩

set_option maxHeartbeats 1150000 in
theorem actual_original_lower_affine_expression_read
    (A : Ix3→Ix3→SpaceModel×ℝ→ℝ) (C : Ix3→SpaceModel×ℝ→ℝ)
    (O : Set (SpaceModel×ℝ)) (o : IsOpen O)
    (a : ∀ i j,ContDiffOn ℝ ∞ (A i j) O) (c : ∀ i,ContDiffOn ℝ ∞ (C i) O)
    (Ω : Opens SpaceModel) (u : SpaceModel→ℝ) (J : MapsTo (fun x=>(x,u x)) Ω O)
    (I : List Ix3) (i : Ix3)
    (U : ∀ x∈Ω,DifferentiableAt ℝ u x)
    (D : ∀ H : List Ix3,H.length<I.length→∀ x∈Ω,
      DifferentiableAt ℝ (actualGraphIteratedAxisDerivative H u) x) :
    EqOn ((actualAffineLowerExpression A C I i).eval u)
      (actualGraphIteratedAffineLower (fun x i j=>A i j (x,u x)) (fun i x=>C i (x,u x)) u I i) Ω := by
  induction I with
  | nil => intro; exact fun _=>rfl
  | cons k I ih =>
    intro x hx
    let Q := actualAffineLowerExpression A C I i
    have H : EqOn (Q.eval u)
        (actualGraphIteratedAffineLower (fun x i j=>A i j (x,u x)) (fun i x=>C i (x,u x)) u I i) Ω :=
      ih (fun L h y hy=>D L (h.trans (Nat.lt_succ_self _)) y hy)
    have He : (Q.eval u)=ᶠ[𝓝 x]
        (actualGraphIteratedAffineLower (fun x i j=>A i j (x,u x)) (fun i x=>C i (x,u x)) u I i) :=
      (Ω.isOpen.eventually_mem hx).mono (fun _ hy=>H hy)
    have dre := eval_differentiate Q k O o (actual_lower_expression_isSmooth A C O o a c I i)
      u x (J hx) (U x hx) (fun L h=>D L (Nat.lt_succ_of_le (h.trans (actual_lower_expression_order A C I i))) x hx)
    have dA (j : Ix3) :
        (((coeff (A i j) : ActualGraphJetExpression).differentiate k).eval u x)=
        actualGraphAxisDerivative k (fun x=>A i j (x,u x)) x :=
      (eval_differentiate (coeff (A i j)) k O o (a i j) u x (J hx) (U x hx)
        (fun L hh=>D L (Nat.lt_succ_of_le (hh.trans (Nat.zero_le _))) x hx)).symm
    change (Q.differentiate k).eval u x+
      (sumThree (fun j=>.mul ((coeff (A i j)).differentiate k) (.word (j::I)))).eval u x=_
    rw [←dre,eval_sumThree]
    have res : actualGraphAxisDerivative k (Q.eval u) x=
        actualGraphAxisDerivative k (actualGraphIteratedAffineLower (fun x i j=>A i j (x,u x))
          (fun i x=>C i (x,u x)) u I i) x :=
      congrArg (fun f : SpaceModel→L[ℝ]ℝ=>f (endUnitAxis k)) He.fderiv_eq
    rw [res]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    change (((coeff (A i j) : ActualGraphJetExpression).differentiate k).eval u x)*
      actualGraphAxisDerivative j (actualGraphIteratedAxisDerivative I u) x=_
    rw [dA j]

theorem actual_original_affine_nondivergence_source_expression
    (A : Ix3→Ix3→SpaceModel×ℝ→ℝ) (C : Ix3→SpaceModel×ℝ→ℝ)
    (O : Set (SpaceModel×ℝ)) (o : IsOpen O)
    (a : ∀ i j,ContDiffOn ℝ ∞ (A i j) O) (c : ∀ i,ContDiffOn ℝ ∞ (C i) O)
    (Ω : Opens SpaceModel) (u : SpaceModel→ℝ) (J : MapsTo (fun x=>(x,u x)) Ω O)
    (I : List Ix3) (U : ∀ x∈Ω,DifferentiableAt ℝ u x)
    (D : ∀ H : List Ix3,H.length≤I.length→∀ x∈Ω,
      DifferentiableAt ℝ (actualGraphIteratedAxisDerivative H u) x) :
    let A' := fun x i j=>A i j (x,u x)
    let C' := actualGraphIteratedAffineLower A' (fun i x=>C i (x,u x)) u I
    let v := fun j=>actualGraphAxisDerivative j (actualGraphIteratedAxisDerivative I u)
    EqOn ((actualAffineSourceExpression A C I).eval u) (actualGraphAffineSlopeSource A' C' v) Ω := by
  intro A' C' v x hx
  have e (i : Ix3) := actual_original_lower_affine_expression_read A C O o a c Ω u J (i::I) i U (fun W h=>D W (Nat.le_of_lt_succ h)) hx
  change (-1:ℝ)*(sumThree (fun i=>actualAffineLowerExpression A C (i::I) i)).eval u x=_
  rw [eval_sumThree,neg_one_mul]
  unfold actualGraphAffineSlopeSource
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [e i]
  change actualGraphAxisDerivative i (C' i) x+(∑ j : Ix3,actualGraphAxisDerivative i (fun y=>A' y i j) x*v j x)=_
  unfold actualGraphAxisDerivative
  ring

end ActualGraphJetExpression
end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.ActualGraphJetExpression.actual_lower_expression_order
#print axioms EMClassification.Tod4.ActualGraphJetExpression.actual_lower_expression_isSmooth
#print axioms EMClassification.Tod4.ActualGraphJetExpression.actual_source_expression_order
#print axioms EMClassification.Tod4.ActualGraphJetExpression.actual_source_expression_isSmooth
#print axioms EMClassification.Tod4.ActualGraphJetExpression.actual_original_lower_affine_expression_read
#print axioms EMClassification.Tod4.ActualGraphJetExpression.actual_original_affine_nondivergence_source_expression
