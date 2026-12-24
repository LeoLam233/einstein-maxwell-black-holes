import TOD4_GRAPH_APPENDIX_ACTUAL_ITERATED_AFFINE_ROWS_R4

/-! Regularity bookkeeping for true word derivatives, and
the arbitrary-order original weak affine rows. The term
subtracted from each row only uses jets through that order. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraph_original_axis_word_regular
    (Ω : Opens SpaceModel) (I : List Ix3) (u : SpaceModel→ℝ) (n : WithTop ENat)
    (uC : ContDiffOn ℝ ((I.length:WithTop ENat)+n) u Ω) :
    ContDiffOn ℝ n (actualGraphIteratedAxisDerivative I u) Ω := by
  induction I generalizing n with
  | nil => simpa [actualGraphIteratedAxisDerivative] using uC
  | cons k I ih =>
    have h : ((k::I).length:WithTop ENat)+n=(I.length:WithTop ENat)+(n+1) := by
      simp [add_comm,add_left_comm]
    rw [h] at uC
    exact actualGraph_axis_derivative_local_regular Ω Ω.isOpen k _ n (ih (n+1) uC)

theorem actualGraph_original_affine_lower_regular
    (Ω : Opens SpaceModel) (I : List Ix3)
    (A : SpaceModel→Matrix Ix3 Ix3 ℝ) (C : Ix3→SpaceModel→ℝ)
    (u : SpaceModel→ℝ) (n : WithTop ENat)
    (a : ∀ i j,ContDiffOn ℝ ((I.length:WithTop ENat)+n) (fun x=>A x i j) Ω)
    (c : ∀ i,ContDiffOn ℝ ((I.length:WithTop ENat)+n) (C i) Ω)
    (uC : ContDiffOn ℝ ((I.length:WithTop ENat)+n) u Ω) :
    ∀ i,ContDiffOn ℝ n (actualGraphIteratedAffineLower A C u I i) Ω := by
  induction I generalizing n with
  | nil => intro i; simpa [actualGraphIteratedAffineLower] using c i
  | cons k I ih =>
    intro i
    have h : ((k::I).length:WithTop ENat)+n=(I.length:WithTop ENat)+(n+1) := by
      simp [add_comm,add_left_comm]
    simp only [h] at a c uC
    have C' := actualGraph_axis_derivative_local_regular Ω Ω.isOpen k _ n (ih (n+1) a c uC i)
    have U := actualGraph_original_axis_word_regular Ω I u (n+1) uC
    have M (j : Ix3) : ContDiffOn ℝ n
        (fun x=>actualGraphAxisDerivative k (fun y=>A y i j) x*
          actualGraphAxisDerivative j (actualGraphIteratedAxisDerivative I u) x) Ω :=
      (actualGraph_axis_derivative_local_regular Ω Ω.isOpen k _ n
        ((a i j).of_le (le_add_of_nonneg_left bot_le))).mul
      (actualGraph_axis_derivative_local_regular Ω Ω.isOpen j _ n U)
    simpa only [actualGraphIteratedAffineLower,Fin.sum_univ_three,add_assoc] using
      C'.add ((M 0).add ((M 1).add (M 2)))

theorem actualGraph_original_affine_all_word_weak
    (Ω : Opens SpaceModel) (I : List Ix3)
    (A : SpaceModel→Matrix Ix3 Ix3 ℝ) (C : Ix3→SpaceModel→ℝ)
    (u : SpaceModel→ℝ)
    (a : ∀ i j,ContDiffOn ℝ ((I.length:WithTop ENat)+1) (fun x=>A x i j) Ω)
    (c : ∀ i,ContDiffOn ℝ ((I.length:WithTop ENat)+1) (C i) Ω)
    (uC : ContDiffOn ℝ ((I.length:WithTop ENat)+1) u Ω)
    (weak : ∀ φ : SpaceModel→ℝ,SmoothLocalTest Ω φ→
      (∫ x,stationaryGraphWeakIntegrand (fun y i=>actualGraphOriginalAffineRow A C u i y) (fun _=>0) φ x)=0) :
    ∀ φ : SpaceModel→ℝ,SmoothLocalTest Ω φ→
      (∫ x,stationaryGraphWeakIntegrand (fun y i=>actualGraphOriginalAffineRow A
        (actualGraphIteratedAffineLower A C u I) (actualGraphIteratedAxisDerivative I u) i y)
        (fun _=>0) φ x)=0 := by
  induction I with
  | nil => exact weak
  | cons k I ih =>
    have h : ((k::I).length:WithTop ENat)+1=(I.length:WithTop ENat)+2 := by
      simp only [List.length_cons,Nat.cast_succ]
      rw [add_assoc,show (1:WithTop ENat)+1=2 by norm_num]
    simp only [h] at a c uC
    have l : (I.length:WithTop ENat)+1≤(I.length:WithTop ENat)+2 := by (gcongr; norm_num)
    let C' := actualGraphIteratedAffineLower A C u I
    let U := actualGraphIteratedAxisDerivative I u
    have a' (i j : Ix3) : ContDiffOn ℝ 1 (fun x=>A x i j) Ω :=
      ((a i j).of_le l).of_le (le_add_of_nonneg_left bot_le)
    have c' (i : Ix3) : ContDiffOn ℝ 1 (C' i) Ω :=
      actualGraph_original_affine_lower_regular Ω I A C u 1
        (fun i j=>(a i j).of_le l) (fun i=>(c i).of_le l) (uC.of_le l) i
    have u' : ContDiffOn ℝ 2 U Ω := actualGraph_original_axis_word_regular Ω I u 2 uC
    have e := ih (fun i j=>(a i j).of_le l) (fun i=>(c i).of_le l) (uC.of_le l)
    exact actualGraph_original_affine_weak_differentiates Ω A C' U k u' a' c' e

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_original_axis_word_regular
#print axioms EMClassification.Tod4.actualGraph_original_affine_lower_regular
#print axioms EMClassification.Tod4.actualGraph_original_affine_all_word_weak
