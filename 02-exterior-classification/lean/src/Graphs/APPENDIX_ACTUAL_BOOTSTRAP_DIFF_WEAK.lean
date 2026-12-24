import TOD4_GRAPH_APPENDIX_ACTUAL_TESTED_CHAIN_LIMIT_R2
import TOD4_SCHAUDER_ACTUAL_HESSIAN_L2_ENERGY_R2
import TOD4_GRAPH_ACTUAL_WEAK_DIFFERENCE_QUOTIENT_R2

/-! One legitimate weak differentiation of the original flux
law, after the first classical Hessian. This is the weak source
for the bootstrapped derivative of the same graph. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraph_weak_flux_sum_of_true_integrals
    (Ω : Opens SpaceModel) (F : Ix3→SpaceModel→ℝ) (G φ : SpaceModel→ℝ)
    (t : SmoothLocalTest Ω φ)
    (f : ∀ i,ContinuousOn (F i) Ω) (g : ContinuousOn G Ω) :
    (∫ x,stationaryGraphWeakIntegrand (fun y i=>F i y) G φ x)=
      (∑ i : Ix3,∫ x,chartDirectional (endUnitAxis i) φ x*F i x)+∫ x,φ x*G x := by
  have h (i : Ix3) : Integrable (fun x=>F i x*chartDirectional (endUnitAxis i) φ x) :=
    ((t.directional (endUnitAxis i)).integrable_mul
      ((f i).locallyIntegrableOn Ω.isOpen.measurableSet)).congr
      (Eventually.of_forall (fun x=>mul_comm _ _))
  have I : Integrable (fun x=>G x*φ x) :=
    (t.integrable_mul (g.locallyIntegrableOn Ω.isOpen.measurableSet)).congr
      (Eventually.of_forall (fun x=>mul_comm _ _))
  change (∫ x,(∑ i : Ix3,F i x*chartDirectional (endUnitAxis i) φ x)+G x*φ x)=_
  rw [integral_add (integrable_finsetSum _ (fun i _=>h i)) I,
    integral_finsetSum _ (fun i _=>h i)]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    apply integral_congr_ae
    exact Eventually.of_forall (fun x=>mul_comm _ _)
  · apply integral_congr_ae
    exact Eventually.of_forall (fun x=>mul_comm _ _)

theorem actualGraph_actual_weak_flux_differentiates
    (Ω : Opens SpaceModel) (F : Ix3→SpaceModel→ℝ) (G : SpaceModel→ℝ)
    (F₁ : ∀ i,ContDiffOn ℝ 1 (F i) Ω) (G₁ : ContDiffOn ℝ 1 G Ω)
    (W : ∀ φ : SpaceModel→ℝ,SmoothLocalTest Ω φ→
      (∫ x,stationaryGraphWeakIntegrand (fun y i=>F i y) G φ x)=0)
    (v : SpaceModel) :
    ∀ φ : SpaceModel→ℝ,SmoothLocalTest Ω φ→
      (∫ x,stationaryGraphWeakIntegrand (fun y i=>chartDirectional v (F i) y)
        (chartDirectional v G) φ x)=0 := by
  intro φ t
  have df (i : Ix3) : ContinuousOn (chartDirectional v (F i)) Ω :=
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_continuousOn
      ((F₁ i).continuousOn_fderiv_of_isOpen Ω.isOpen (by simp)))
  have dg : ContinuousOn (chartDirectional v G) Ω :=
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_continuousOn
      (G₁.continuousOn_fderiv_of_isOpen Ω.isOpen (by simp)))
  rw [actualGraph_weak_flux_sum_of_true_integrals Ω _ _ φ t df dg]
  have h (i : Ix3) : (∫ x,chartDirectional (endUnitAxis i) φ x*chartDirectional v (F i) x)=
      -(∫ x,chartDirectional (endUnitAxis i) (chartDirectional v φ) x*F i x) := by
    have E := actualGraph_integrate_smooth_flux_on_test Ω v (F i)
      (chartDirectional (endUnitAxis i) φ) (t.directional (endUnitAxis i)) (F₁ i)
    have X : chartDirectional v (chartDirectional (endUnitAxis i) φ)=
        chartDirectional (endUnitAxis i) (chartDirectional v φ) :=
      actualGraphDir_deriv_commute φ v (endUnitAxis i) t.1
    rw [X] at E
    linarith only [E]
  have q : (∫ x,φ x*chartDirectional v G x)=-(∫ x,chartDirectional v φ x*G x) := by
    have E := actualGraph_integrate_smooth_flux_on_test Ω v G φ t G₁
    linarith only [E]
  have T := W _ (t.directional v)
  rw [actualGraph_weak_flux_sum_of_true_integrals Ω F G _ (t.directional v)
    (fun i=>(F₁ i).continuousOn) G₁.continuousOn] at T
  simp_rw [h,q,Finset.sum_neg_distrib]
  linarith only [T]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_weak_flux_sum_of_true_integrals
#print axioms EMClassification.Tod4.actualGraph_actual_weak_flux_differentiates
