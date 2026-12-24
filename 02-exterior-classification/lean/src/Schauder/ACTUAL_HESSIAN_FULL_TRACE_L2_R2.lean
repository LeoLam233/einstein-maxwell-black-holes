import TOD4_SCHAUDER_ACTUAL_HESSIAN_L2_ENERGY_R2
import TOD4_GRAPH_ACTUAL_H2_SCALAR_SOURCE_FIRST_ORDER
import DOC_ACTUAL_END_METRIC_READ_R3

/-! The true Euclidean Hessian identity on the same compact core.
No elliptic operator is postulated: the Laplacian is the trace of
the twice differentiated compact function. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators ENNReal
noncomputable section

def graphCoreHessian (u : SpaceModel→ℝ) (x : SpaceModel) (i j : Ix3) : ℝ :=
  graphDir (endUnitAxis i) (graphDir (endUnitAxis j) u) x

def graphCoreLaplacian (u : SpaceModel→ℝ) (x : SpaceModel) : ℝ :=
  ∑ i : Ix3,graphCoreHessian u x i i

theorem graphCoreHessian_smooth (u : SpaceModel→ℝ) (hu : ContDiff ℝ ∞ u) (i j : Ix3) :
    ContDiff ℝ ∞ (fun x=>graphCoreHessian u x i j) :=
  graphDir_smooth _ _ (graphDir_smooth _ _ hu)

theorem graphCoreHessian_compact (u : SpaceModel→ℝ) (hu : HasCompactSupport u) (i j : Ix3) :
    HasCompactSupport (fun x=>graphCoreHessian u x i j) :=
  graphDir_compact _ _ (graphDir_compact _ _ hu)

theorem actualGraph_full_Hessian_L2_trace_identity
    (u : SpaceModel→ℝ) (hu : ContDiff ℝ ∞ u) (hU : HasCompactSupport u) :
    (∫ x,∑ i : Ix3,∑ j : Ix3,(graphCoreHessian u x i j)^2)=
      ∫ x,(graphCoreLaplacian u x)^2 := by
  let J (i j : Ix3) := fun x=>graphCoreHessian u x i j
  have I (i j : Ix3) : Integrable (fun x=>(J i j x)^2) :=
    ((graphCoreHessian_smooth u hu i j).continuous.pow 2).integrable_of_hasCompactSupport
      (by simp only [pow_two]; exact (graphCoreHessian_compact u hU i j).mul_right)
  have P (i j : Ix3) : Integrable (fun x=>J i i x*J j j x) :=
    Continuous.integrable_of_hasCompactSupport
      ((graphCoreHessian_smooth u hu i i).continuous.mul (graphCoreHessian_smooth u hu j j).continuous)
      (graphCoreHessian_compact u hU i i).mul_right
  have H (i j : Ix3) : (∫ x,J i j x^2)=∫ x,J i i x*J j j x :=
    actualGraph_Hessian_mixed_to_diagonal_L2 u (endUnitAxis i) (endUnitAxis j) hu hU
  have T : (fun x=>(graphCoreLaplacian u x)^2)=(fun x=>∑ i : Ix3,∑ j : Ix3,J i i x*J j j x) := by
    funext x
    unfold graphCoreLaplacian
    rw [pow_two,Finset.sum_mul]
    simp only [Finset.mul_sum,J]
  rw [T]
  change (∫ x,∑ i : Ix3,∑ j : Ix3,J i j x^2)=_
  rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>I i j)),
    integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>P i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _=>I i j),integral_finsetSum _ (fun j _=>P i j)]
  exact Finset.sum_congr rfl (fun j _=>H i j)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_full_Hessian_L2_trace_identity
