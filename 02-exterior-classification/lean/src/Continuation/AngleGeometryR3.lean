import TOD4_GRAPH_ACTUAL_OBSERVER_MATRIX_JETS_R4
import TOD4_TOD5_GRAPH_ACTUAL_THE_TRUE_STATIONARY_REGRAPH_PRESERVES_THE_EXACT_INVERSE_SECOND_DIFFERENTIAL_AND_ITS_QUANTITATIVE_PRICE_R4
import TOD4_GRAPH_ACTUAL_OBSERVER_PHYSICAL_JETS_R6
import TOD4_GRAPH_ACTUAL_OBSERVER_TENSOR_COORDINATES_R4
import TOD4_GRAPH_ACTUAL_NATIVE_MAXIMAL_TRACE_RECHART

namespace EMClassification.Tod4
open Set Filter Function Metric ContinuousLinearMap Matrix TopologicalSpace
open Tod3.SpinWeak Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

set_option maxHeartbeats 0 in
/-- The derivative of the true maximal trace in the true induced normal
coordinates is zero, supplying the differentiated trace term of
contracted Codazzi. The derivative of the inverse induced metric is
paid by the same metric's zero first jet. -/
theorem c30rLead14_normal_chart_differentiated_shape_trace_from_actual_maximality
    (H K : SpatialCov2) (U : Set SpaceModel) (UO : IsOpen U)
    (x v : SpaceModel) (X : x∈U)
    (HS : ∀ i j,ContDiffOn ℝ ∞ (fun y=>H y i j) U)
    (HI : ∀ y∈U,IsUnit (H y).det)
    (H0 : H x=1) (HD : graphMetricD H x v=0)
    (KD : ∀ i j,DifferentiableAt ℝ (fun y=>K y i j) x)
    (max : (fun y=>((H y)⁻¹*K y).trace) =ᶠ[𝓝 x] (fun _=>0)) :
    (∑ i : Ix3,fderiv ℝ (fun y=>K y i i) x v)=0 := by
  let A := fun y=>(H y)⁻¹
  have A0 : A x=1 := by simp [A,H0]
  have AD : graphMetricD A x v=0 := by
    change graphMetricD (fun y=>(H y)⁻¹) x v=0
    rw [actualGraph_matrix_inverse_first H U UO HS HI x v X,HD,mul_zero,zero_mul,neg_zero]
  have ad (i j : Ix3) : fderiv ℝ (fun y=>A y i j) x v=0 :=
    congrArg (fun m : Matrix Ix3 Ix3 ℝ=>m i j) AD
  have AC (i j : Ix3) : DifferentiableAt ℝ (fun y=>A y i j) x :=
    (((actualMatrix_inverse_coefficient_contDiffOn U H HS
      (fun y Y=>(HI y Y).ne_zero) i j).contDiffAt (UO.mem_nhds X)).differentiableAt (by simp))
  let F (i : Ix3) (y : SpaceModel) := ∑ j : Ix3,A y i j*K y j i
  have FD (i : Ix3) : DifferentiableAt ℝ (F i) x :=
    DifferentiableAt.fun_sum (fun j _=>(AC i j).mul (KD j i))
  have first (i : Ix3) : fderiv ℝ (F i) x v=fderiv ℝ (fun y=>K y i i) x v := by
    change fderiv ℝ (fun y=>∑ j : Ix3,A y i j*K y j i) x v=_
    rw [fderiv_fun_sum (𝕜:=ℝ) (u:=Finset.univ) (A:=fun j y=>A y i j*K y j i)
      (fun j _=>(AC i j).mul (KD j i)),_root_.sum_apply]
    have term (j : Ix3) : fderiv ℝ (fun y=>A y i j*K y j i) x v=
        if i=j then fderiv ℝ (fun y=>K y i i) x v else 0 := by
      have deriv := ((AC i j).hasFDerivAt.fun_mul (KD j i).hasFDerivAt).fderiv
      have same := congrArg (fun f : SpaceModel→L[ℝ]ℝ => f v) deriv
      rw [same]
      simp only [ContinuousLinearMap.add_apply,_root_.smul_apply,smul_eq_mul,ad,mul_zero,add_zero,A0]
      by_cases E : i=j
      · subst j
        simp
      · simp [Matrix.one_apply,E]
    simp_rw [term]
    simp
  have fixed : (fun y=>∑ i : Ix3,F i y)=ᶠ[𝓝 x] (fun _=>0) := max
  have E := congrArg (fun L : SpaceModel→L[ℝ]ℝ=>L v) fixed.fderiv_eq
  rw [fderiv_fun_sum (fun i _=>FD i),(hasFDerivAt_const (c:=(0:ℝ)) x).fderiv] at E
  simpa only [_root_.sum_apply,_root_.zero_apply,first] using E

/-- Ambient covariant Hessian of the actual temporal function, in the
physical chart used for the same maximum estimate. -/
def c30rLead14ActualClockHessian (G : Cov2) (σ : SpaceTimeModel→ℝ) (p a b : SpaceTimeModel) : ℝ :=
  fderiv ℝ (fderiv ℝ σ) p a b - fderiv ℝ σ p (chartGamma G p a b)

set_option maxHeartbeats 0 in
/-- On the true maximal graph in an induced normal frame, the trace of
the pulled clock Hessian involves only its ambient covariant Hessian.
The acceleration of the graph cancels by its own actual maximal trace,
not by an auxiliary estimate on graph curvature. -/
theorem c30rLead14_true_maximal_clock_has_no_extra_shape_term
    (G : Cov2) (σ : SpaceTimeModel→ℝ) (j : SpaceModel→SpaceTimeModel)
    (x : SpaceModel) (z : Ix3→SpaceModel)
    (J : ContDiffAt ℝ 2 j x) (S : ContDiffAt ℝ 2 σ (j x))
    (near : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ j y ∧ DifferentiableAt ℝ σ (j y))
    (n : SpaceTimeModel) (k : Ix3→ℝ)
    (split : ∀ i,immersionSecond G j x (z i) (z i)=k i • n)
    (max : ∑ i : Ix3,k i=0) :
    (∑ i : Ix3,fderiv ℝ (fderiv ℝ (σ∘j)) x (z i) (z i))=
      ∑ i : Ix3,c30rLead14ActualClockHessian G σ (j x) (fderiv ℝ j x (z i)) (fderiv ℝ j x (z i)) := by
  let H := c30rLead14ActualClockHessian G σ (j x)
  let ds := fderiv ℝ σ (j x)
  have realTrace : (∑ i : Ix3,immersionSecond G j x (z i) (z i))=0 := by
    simp_rw [split,←Finset.sum_smul,max,zero_smul]
  have term (i : Ix3) :
      fderiv ℝ (fderiv ℝ (σ∘j)) x (z i) (z i)=
        H (fderiv ℝ j x (z i)) (fderiv ℝ j x (z i))+ds (immersionSecond G j x (z i) (z i)) := by
    rw [actualGraph_true_second_differential_of_a_native_composition_keeps_both_actual_terms
      j σ x (z i) (z i) J S near,immersionSecond_apply]
    simp only [H,c30rLead14ActualClockHessian,map_add,ds]
    ring
  simp_rw [term]
  rw [Finset.sum_add_distrib,←map_sum,realTrace,map_zero,add_zero]

/-- Actual graph derivatives of the temporal clock against a genuine
orthonormal tangent frame are measured by exactly the old normal
observer. This pays the sign/factor used by the weighted angle. -/
theorem c30rLead14_actual_clock_first_derivative_uses_its_own_observer
    (G : Cov2) (σ : SpaceTimeModel→ℝ) (j : SpaceModel→SpaceTimeModel)
    (x u : SpaceModel) (hG : IsUnit (G (j x)).det)
    (ds : DifferentiableAt ℝ σ (j x)) (dj : DifferentiableAt ℝ j x)
    (q : 0<graphActualClockSquare G σ (j x)) :
    fderiv ℝ (σ∘j) x u =
      -(graphActualClockSquare G σ (j x))^((1/2):ℝ) *
        chartB G (j x) (fderiv ℝ j x u) (graphActualTemporalObserver G σ (j x)) := by
  have eq : fderiv ℝ (σ∘j) x=(fderiv ℝ σ (j x)).comp (fderiv ℝ j x) :=
    (ds.hasFDerivAt.comp x dj.hasFDerivAt).fderiv
  rw [eq,ContinuousLinearMap.comp_apply,
    ←actualGraph_clockGradient_written G σ (j x) hG (fderiv ℝ j x u)]
  unfold graphActualTemporalObserver
  rw [map_smul,smul_eq_mul,←mul_assoc,neg_mul_neg,←Real.rpow_add q]
  norm_num

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_normal_chart_differentiated_shape_trace_from_actual_maximality
#print axioms EMClassification.Tod4.c30rLead14_true_maximal_clock_has_no_extra_shape_term
#print axioms EMClassification.Tod4.c30rLead14_actual_clock_first_derivative_uses_its_own_observer
