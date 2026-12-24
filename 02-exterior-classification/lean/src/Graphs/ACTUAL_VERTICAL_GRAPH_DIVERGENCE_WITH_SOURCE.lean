import TOD4_GRAPH_MEAN_CURVATURE_R8
import integration_tod3.SpinActualNativeSpinCurrent

/-! A vertical chart in the compactness proof need not be
stationary. Pulling the true spacetime divergence to the very
same graph produces a lower-order source with the time row of
the flux. It is not valid to silently drop this row. -/
namespace EMClassification.Tod4
open Set Filter Function Metric ContinuousLinearMap
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

def actualGraphVerticalRead (u : SpaceModel→ℝ) (y : SpaceModel) : ℝ×SpaceModel := (u y,y)

def actualGraphVerticalDiv (Q : Ix4→ℝ×SpaceModel→ℝ) (z : ℝ×SpaceModel) : ℝ :=
  (fderiv ℝ (Q 0) z) (1,0)+∑ i : Ix3,(fderiv ℝ (Q i.succ) z) (0,endUnitAxis i)

def actualGraphVerticalSource (Q : Ix4→ℝ×SpaceModel→ℝ) (u : SpaceModel→ℝ) (y : SpaceModel) : ℝ :=
  let z := actualGraphVerticalRead u y
  (∑ i : Ix3,(fderiv ℝ (Q i.succ) z) (1,0)*(fderiv ℝ u y) (endUnitAxis i))-
    (fderiv ℝ (Q 0) z) (1,0)

set_option maxHeartbeats 1450000 in
theorem actualGraph_regraph_written_nonstationary_divergence_keeps_exact_time_source
    (Q : Ix4→ℝ×SpaceModel→ℝ) (u : SpaceModel→ℝ) (y : SpaceModel)
    (hu : DifferentiableAt ℝ u y) (D : ∀ a,DifferentiableAt ℝ (Q a) (actualGraphVerticalRead u y)) :
    actualGraphVerticalDiv Q (actualGraphVerticalRead u y)=
      (∑ i : Ix3,chartDirectional (endUnitAxis i) (Q i.succ∘actualGraphVerticalRead u) y)-
        actualGraphVerticalSource Q u y := by
  let z := actualGraphVerticalRead u y
  let U := fderiv ℝ u y
  have hU : HasFDerivAt (actualGraphVerticalRead u) (U.prod (ContinuousLinearMap.id ℝ SpaceModel)) y :=
    hu.hasFDerivAt.prodMk (hasFDerivAt_id y)
  have row (i : Ix3) :
      chartDirectional (endUnitAxis i) (Q i.succ∘actualGraphVerticalRead u) y=
        (fderiv ℝ (Q i.succ) z) (0,endUnitAxis i)+
          (fderiv ℝ (Q i.succ) z) (1,0)*U (endUnitAxis i) := by
    let L := fderiv ℝ (Q i.succ) z
    change (fderiv ℝ (Q i.succ∘actualGraphVerticalRead u) y) (endUnitAxis i)=_
    rw [((D i.succ).hasFDerivAt.comp y hU).fderiv]
    change L (U (endUnitAxis i),endUnitAxis i)=_
    rw [show (U (endUnitAxis i),endUnitAxis i)=(0,endUnitAxis i)+
          U (endUnitAxis i) • ((1,0):ℝ×SpaceModel) by
      apply Prod.ext
      · simp
      · simp, map_add,map_smul,smul_eq_mul,mul_comm (U (endUnitAxis i))]
  unfold actualGraphVerticalDiv actualGraphVerticalSource
  simp only [row,Finset.sum_add_distrib]
  ring

theorem actualGraph_same_maximal_vertical_roots_solve_only_the_true_inhomogeneous_equation
    (Q : Ix4→ℝ×SpaceModel→ℝ) (u : SpaceModel→ℝ) (y : SpaceModel)
    (hu : DifferentiableAt ℝ u y) (D : ∀ a,DifferentiableAt ℝ (Q a) (actualGraphVerticalRead u y)) :
    actualGraphVerticalDiv Q (actualGraphVerticalRead u y)=0 ↔
      (∑ i : Ix3,chartDirectional (endUnitAxis i) (Q i.succ∘actualGraphVerticalRead u) y)=
        actualGraphVerticalSource Q u y := by
  rw [actualGraph_regraph_written_nonstationary_divergence_keeps_exact_time_source Q u y hu D,sub_eq_zero]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_regraph_written_nonstationary_divergence_keeps_exact_time_source
#print axioms EMClassification.Tod4.actualGraph_same_maximal_vertical_roots_solve_only_the_true_inhomogeneous_equation