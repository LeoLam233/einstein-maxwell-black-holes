import TOD4_GRAPH_APPENDIX_ACTUAL_ITERATED_AFFINE_ROWS_R4
import TOD4_GRAPH_APPENDIX_ACTUAL_HOLDER_HESSIAN_CLASSICAL_R2

/-! Put the finite list of actual directional derivatives
back into the Fréchet derivative on the same original
open chart, at every finite order. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraph_native_fderiv_assembled_axes (u : SpaceModel→ℝ) :
    (fderiv ℝ u)=actualGraphDerivativeAssemble (fun x i=>actualGraphAxisDerivative i u x) := by
  funext x
  ext v
  rw [actualGraphDerivativeAssemble_reads]
  calc
    (fderiv ℝ u x) v = (fderiv ℝ u x) (∑ i : Ix3,v i • endUnitAxis i) :=
      congrArg (fderiv ℝ u x) (sum_smul_endUnitAxis v).symm
    _ = ∑ i : Ix3,v i*actualGraphAxisDerivative i u x := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact (fderiv ℝ u x).map_smul (v i) (endUnitAxis i)

theorem actualGraph_recompose_all_axes_local_regular
    (Ω : Opens SpaceModel) (u : SpaceModel→ℝ) (n : WithTop ENat) (hn : n≠ω)
    (d : DifferentiableOn ℝ u Ω)
    (U : ∀ i,ContDiffOn ℝ n (actualGraphAxisDerivative i u) Ω) :
    ContDiffOn ℝ (n+1) u Ω := by
  apply (contDiffOn_succ_iff_fderiv_of_isOpen Ω.isOpen).mpr
  have A : ContDiffOn ℝ n (fderiv ℝ u) Ω := by
    rw [actualGraph_native_fderiv_assembled_axes]
    unfold actualGraphDerivativeAssemble
    let P := fun i : Ix3=>(show SpaceModel→L[ℝ]ℝ from PiLp.proj 2 (fun _ : Ix3=>ℝ) i)
    have D (i : Ix3) : ContDiffOn ℝ n (fun x=>actualGraphAxisDerivative i u x • P i) Ω :=
      (U i).smul contDiffOn_const
    have q : (fun x=>∑ i : Ix3,actualGraphAxisDerivative i u x • P i)=
        (fun x=>actualGraphAxisDerivative 0 u x • P 0+
          (actualGraphAxisDerivative 1 u x • P 1+actualGraphAxisDerivative 2 u x • P 2)) := by
      funext x
      rw [Fin.sum_univ_three]
      abel
    change ContDiffOn ℝ n (fun x=>∑ i : Ix3,actualGraphAxisDerivative i u x • P i) Ω
    rw [q]
    exact (D 0).add ((D 1).add (D 2))
  exact ⟨d,fun h=>(hn h).elim,A⟩

theorem actualGraph_axis_words_append
    (u : SpaceModel→ℝ) (L R : List Ix3) :
    actualGraphIteratedAxisDerivative (L++R) u=
      actualGraphIteratedAxisDerivative L (actualGraphIteratedAxisDerivative R u) := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    change actualGraphAxisDerivative i (actualGraphIteratedAxisDerivative (L++R) u)=
      actualGraphAxisDerivative i (actualGraphIteratedAxisDerivative L (actualGraphIteratedAxisDerivative R u))
    rw [ih]

theorem actualGraph_all_top_axis_words_return_two_orders
    (Ω : Opens SpaceModel) (n : ℕ) (u : SpaceModel→ℝ)
    (U : ContDiffOn ℝ ((n:WithTop ENat)+1) u Ω)
    (L : ∀ I : List Ix3,I.length=n→ContDiffOn ℝ 2 (actualGraphIteratedAxisDerivative I u) Ω) :
    ContDiffOn ℝ ((n:WithTop ENat)+2) u Ω := by
  induction n generalizing u with
  | zero => simpa [actualGraphIteratedAxisDerivative] using L [] rfl
  | succ n ih =>
    have c : (Nat.succ n:WithTop ENat)+1=((n:WithTop ENat)+1)+1 := by simp [Nat.succ_eq_add_one]
    have d : (Nat.succ n:WithTop ENat)+2=((n:WithTop ENat)+2)+1 := by
      simp [Nat.succ_eq_add_one,add_assoc,add_comm,add_left_comm]
    rw [c] at U
    rw [d]
    refine actualGraph_recompose_all_axes_local_regular Ω u _ (by simp) (U.differentiableOn (by simp)) ?_
    intro k
    refine ih (actualGraphAxisDerivative k u)
      (actualGraph_axis_derivative_local_regular Ω Ω.isOpen k u _ U) ?_
    intro I l
    have N : (I++[k]).length=n+1 := by simp [l]
    have P := L (I++[k]) N
    rw [actualGraph_axis_words_append] at P
    exact P

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_native_fderiv_assembled_axes
#print axioms EMClassification.Tod4.actualGraph_recompose_all_axes_local_regular
#print axioms EMClassification.Tod4.actualGraph_axis_words_append
#print axioms EMClassification.Tod4.actualGraph_all_top_axis_words_return_two_orders
