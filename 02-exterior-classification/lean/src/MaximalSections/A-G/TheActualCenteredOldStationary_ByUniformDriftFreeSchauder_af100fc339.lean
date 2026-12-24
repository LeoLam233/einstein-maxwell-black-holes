import TOD4_SCHAUDER_ACTUAL_PHYSICAL_UNIFORM_HESSIAN_R8
import TOD4_SCHAUDER_ACTUAL_SMALL_HEIGHT_TRUE_LOWER_PRICES_R2

namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix
open Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel

/-- The actual classical heights have common first and second
center estimates directly on the one fixed true Cartesian ball.
The fixed-horizontal part of the genuine stationary flux is
the whole source, so there is no new drift to freeze or a
subsequence of centers to choose. -/
theorem c30rTod5_the_same_actual_cartesian_graph_gets_both_centered_first_and_second_jet_rates_from_its_own_small_height_and_load
    (α ℓ B:ℝ)(αp:0<α)(α1:α<1)(ℓp:0<ℓ)(B0:0≤B):
    ∃C≥0,∀ (u f:V→ℝ)(A:V→Matrix Ix3 Ix3 ℝ)(H S:ℝ),0≤H→0≤S→
      ContDiffOn ℝ ∞ u (ball (0:V) 1) →
      (∀x∈ball (0:V) (1/2),|u x|≤H) →
      ActualGraphLocalScalarHolderBound (ball (0:V) (1/2)) α S f →
      (∀i j,ActualGraphLocalScalarHolderBound (ball (0:V) (1/2)) α B (fun x=>A x i j)) →
      (∀x∈ball (0:V) (1/2),∀i j,A x i j=A x j i) →
      (∀x∈ball (0:V) (1/2),∀v:V,ℓ*‖v‖^2≤spinPhysicalQuadratic (A x) (fun i=>v i)) →
      EqOn (actualNewtonMatrixContraction A (graphCoreHessian u)) f (ball (0:V) (1/2)) →
      (∀i:Ix3,|graphDir (endUnitAxis i) u 0|≤C*(H+S)) ∧
      ∀i j:Ix3,|graphCoreHessian u 0 i j|≤C*(H+S):=by
  obtain ⟨D,D0,hd⟩:=actualGraph_true_interior_uniform_Hessian α ℓ B αp α1 ℓp B0
  obtain ⟨J,J0,_,_,_,_,hj⟩:=actualGraph_true_small_height_lower_Holder_prices_with_drift
    α ℓ B 0 (1/2) αp α1 ℓp B0 le_rfl (by norm_num) (by norm_num)
  let C:=J+4*D
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro u f A H S H0 S0 us uh fH aH sym ell eq
  have u₂:ContDiffOn ℝ 2 u (ball (0:V) (2*(1/2))) := by
    simpa only [show (2:ℝ)*(1/2)=1 by norm_num] using (us.of_le (show (2:WithTop ENat)≤∞ by simp))
  have bH:∀i:Ix3,ActualGraphLocalScalarHolderBound (ball (0:V) (1/2)) α 0 (fun _:V=>0):=by
    intro i
    constructor
    · intro x X; simp
    · intro x X y Y; simp
  have eqd:EqOn (actualNewtonMatrixContraction A (graphCoreHessian u))
      (actualGraphDriftCorrectedLoad f (fun _ _=>0) u) (ball (0:V) (1/2)):=by
    intro x X
    simpa only [actualGraphDriftCorrectedLoad,zero_mul,Finset.sum_const_zero,sub_zero] using eq X
  have first:=(hj 0 u f A (fun _ _=>0) H S H0 S0 u₂ uh fH aH bH sym ell eqd).1
  have second:=hd 0 (1/2) (by norm_num) (by norm_num) u f A H S H0 S0 u₂ uh fH aH sym ell
    (fun x X=>eq X)
  refine ⟨fun i=>?_ ,fun i j=>?_⟩
  · exact ((first i).1 0 (mem_closedBall_self (by norm_num))).trans
      (mul_le_mul_of_nonneg_right (by dsimp [C];linarith only [D0]) (add_nonneg H0 S0))
  · have price:=second 0 (mem_ball_self (by norm_num)) i j
    have w:|graphCoreHessian u 0 i j|≤4*D*(H+S):=by linarith only [price]
    exact w.trans (mul_le_mul_of_nonneg_right (by dsimp [C];linarith only [J0]) (add_nonneg H0 S0))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_actual_cartesian_graph_gets_both_centered_first_and_second_jet_rates_from_its_own_small_height_and_load
