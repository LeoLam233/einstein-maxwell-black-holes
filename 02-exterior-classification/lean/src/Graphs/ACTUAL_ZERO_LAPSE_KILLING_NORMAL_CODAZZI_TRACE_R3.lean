import TOD4_GRAPH_ACTUAL_ANGLE_NORMAL_TRACE_R2
import TOD2_NORM_ACTUAL_RICCI_HAMILTONIAN_SLOTS

/-! Trace the derivative of the same normal with the tangential
Killing component retained. Codazzi has the opposite mixed
Ricci sign from the ambient Killing curvature trace. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology ContDiff BigOperators
noncomputable section

set_option maxRecDepth 4200 in
theorem actualGraph_normal_pair_contracted_codazzi_same_frame
    (G : Cov2) (j n : SpaceModel→SpaceTimeModel) (x : SpaceModel)
    (z : Ix3→SpaceModel) (k : Ix3→Ix3→SpaceModel→ℝ) (V : SpaceTimeModel)
    (hj : ContDiffAt ℝ (1+1) j x) (hk : ∀ i l,DifferentiableAt ℝ (k i l) x)
    (hW : ∀ i,(fun y=>normCutPullNabla G j n y (z i)) =ᶠ[𝓝 x]
      (fun y=>∑ l : Ix3,k i l y • fderiv ℝ j y (z l)))
    (hSplit : ∀ i l,immersionSecond G j x (z i) (z l)=k i l x • n x)
    (e : Ix4→SpaceTimeModel) (eJ : ∀ i : Ix3,fderiv ℝ j x (z i)=e i.succ)
    (hCod : ∀ l, (∑ i : Ix3,fderiv ℝ (k i l) x (z i))=
      normActualHamiltonianRicci G (j x) e 0 l.succ) :
    let g := chartB G (j x)
    let v := -g (n x) V
    let b := fun l : Ix3=>g (e l.succ) V;
    -(∑ i : Ix3,g (normCutPullNabla G j
      (fun y=>normCutPullNabla G j n y (z i)) x (z i)) V)=
      v*(∑ i : Ix3,∑ l : Ix3,(k i l x)^2) -
      ∑ l : Ix3,b l*normActualHamiltonianRicci G (j x) e 0 l.succ := by
  intro g v b
  have H := actualGraph_laplace_normal_pair_read G j n x z k V hj hk hW hSplit
  have T :
      (∑ i : Ix3,∑ l : Ix3,fderiv ℝ (k i l) x (z i)*g (fderiv ℝ j x (z l)) V)=
      ∑ l : Ix3,b l*normActualHamiltonianRicci G (j x) e 0 l.succ := by
    simp only [eJ]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    change (∑ i : Ix3,fderiv ℝ (k i l) x (z i)*b l)=_
    rw [←Finset.sum_mul,hCod,mul_comm]
  rw [←T]
  exact H

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_normal_pair_contracted_codazzi_same_frame
