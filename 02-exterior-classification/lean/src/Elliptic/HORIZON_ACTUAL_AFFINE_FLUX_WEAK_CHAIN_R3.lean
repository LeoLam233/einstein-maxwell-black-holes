import TOD4_GRAPH_APPENDIX_ACTUAL_C1_MULTIPLIER_WEAK_R2
import TOD4_GRAPH_APPENDIX_ACTUAL_TESTED_CHAIN_LIMIT_R2
import TOD4_SCHAUDER_ACTUAL_WEAK_CONST_FRAME_R2

/-! Exact tested chain rule for the original physical affine
slope law A(x,b) Db+C(x,b), without separately approximating
the true Hessian by a different graph. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraph_original_affine_slope_flux_weak_chain
    (z : SpaceModel) (r R : ℝ) (hr : r<R) (i : Ix3)
    (V W A : Ix3→SpaceModel→ℝ) (C : SpaceModel→ℝ)
    (vI : ∀ j,IntegrableOn (V j) (closedBall z R) volume)
    (wI : ∀ j,IntegrableOn (W j) (closedBall z R) volume)
    (aC : ∀ j,ContDiffOn ℝ 1 (A j) (ball z R))
    (cC : ContDiffOn ℝ 1 C (ball z R))
    (weak : ∀ j,TestedWeakDerivative volume ⟨ball z R,isOpen_ball⟩ (endUnitAxis i) (V j) (W j)) :
    TestedWeakDerivative volume ⟨ball z r,isOpen_ball⟩ (endUnitAxis i)
      (fun x=>(∑ j : Ix3,A j x*V j x)+C x)
      (fun x=>(∑ j : Ix3,(chartDirectional (endUnitAxis i) (A j) x*V j x+A j x*W j x))+
        chartDirectional (endUnitAxis i) C x) := by
  let U : Opens SpaceModel := ⟨ball z r,isOpen_ball⟩
  let a := endUnitAxis i
  let L := fun j x=>A j x*V j x
  let D := fun j x=>chartDirectional a (A j) x*V j x+A j x*W j x
  have inc : (U : Set SpaceModel)⊆ball z R := ball_subset_ball hr.le
  have vL (j : Ix3) : LocallyIntegrableOn (V j) U volume :=
    ((vI j).mono_set (inc.trans ball_subset_closedBall)).locallyIntegrableOn
  have wL (j : Ix3) : LocallyIntegrableOn (W j) U volume :=
    ((wI j).mono_set (inc.trans ball_subset_closedBall)).locallyIntegrableOn
  have A₀ (j : Ix3) : ContinuousOn (A j) U := (aC j).continuousOn.mono inc
  have A₁ (j : Ix3) : ContinuousOn (chartDirectional a (A j)) U :=
    ((ContinuousLinearMap.apply ℝ ℝ a).continuous.comp_continuousOn
      ((aC j).continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num))).mono inc
  have li (j : Ix3) : LocallyIntegrableOn (L j) U volume :=
    (vL j).continuousOn_mul (A₀ j) U.isOpen.isLocallyClosed
  have di (j : Ix3) : LocallyIntegrableOn (D j) U volume :=
    ((vL j).continuousOn_mul (A₁ j) U.isOpen.isLocallyClosed).add
      ((wL j).continuousOn_mul (A₀ j) U.isOpen.isLocallyClosed)
  have C₁ : ContDiffOn ℝ 1 C U := cC.mono inc
  have C₀ : ContinuousOn (chartDirectional a C) U :=
    (ContinuousLinearMap.apply ℝ ℝ a).continuous.comp_continuousOn
      (C₁.continuousOn_fderiv_of_isOpen U.isOpen (by norm_num))
  have pL (j : Ix3) : TestedWeakDerivative volume U a (L j) (D j) :=
    actualGraph_actual_C1_multiplier_on_smaller_ball z r R hr (V j) (W j) (A j) i (vI j) (wI j) (aC j) (weak j)
  have S := actualGraph_tested_weak_derivative_const_row U L D (fun _=>1) a li di pL
  intro φ hφ
  have s := S φ hφ
  simp only [one_mul] at s
  have c := actualGraph_integrate_smooth_flux_on_test U a C φ hφ C₁
  change (∫ x,φ x*((∑ j : Ix3,D j x)+chartDirectional a C x))=
    -(∫ x,chartDirectional a φ x*((∑ j : Ix3,L j x)+C x))
  simp_rw [mul_add]
  have I₀ : Integrable (fun x=>φ x*∑ j : Ix3,D j x) :=
    by
      simp_rw [Finset.mul_sum]
      exact integrable_finsetSum _ (fun j _=>hφ.integrable_mul (di j))
  have I₁ : Integrable (fun x=>φ x*chartDirectional a C x) :=
    hφ.integrable_mul (C₀.locallyIntegrableOn U.isOpen.measurableSet)
  have I₂ : Integrable (fun x=>chartDirectional a φ x*∑ j : Ix3,L j x) :=
    by
      simp_rw [Finset.mul_sum]
      exact integrable_finsetSum _ (fun j _=>(hφ.directional a).integrable_mul (li j))
  have I₃ : Integrable (fun x=>chartDirectional a φ x*C x) :=
    (hφ.directional a).integrable_mul (C₁.continuousOn.locallyIntegrableOn U.isOpen.measurableSet)
  rw [integral_add I₀ I₁,integral_add I₂ I₃]
  linarith only [s,c]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_original_affine_slope_flux_weak_chain
