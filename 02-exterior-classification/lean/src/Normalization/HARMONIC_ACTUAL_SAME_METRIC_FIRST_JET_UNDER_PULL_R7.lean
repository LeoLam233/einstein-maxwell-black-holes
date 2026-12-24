import TOD2_NORM_HARMONIC_ACTUAL_INVERSE_JACOBIAN_FIRST_JET_ON_SAME_CUT_R6
import integration_tod3.RestActualBornHarmonicPhysicalChart
import Mathlib.Data.Matrix.Mul

/-! Exact pullback of the original spacetime metric on the original
end. It is the same stationary chart, not a separately approximated or
renormalized metric. -/
namespace EMClassification
open Set Filter Function Matrix Tod4
open EMClassification.Tod3.RestHarmonic EMClassification.Tod3.ChartCovariance
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem norm_actual_rest_relative_first_jet_of_same_far_germ
    (f g:SpaceModel→ℝ) (a b S:ℝ) (F:NormActualRestRelativeFirstJet f a b)
    (E:∀x:SpaceModel,S<‖x‖→g x=f x) :
    NormActualRestRelativeFirstJet g a b := by
  obtain ⟨R,C,R1,C0,F⟩ := F
  refine ⟨max R S,C,R1.trans (le_max_left _ _),C0,?_⟩
  intro x X
  obtain ⟨D,V,P⟩ := F x ((le_max_left _ _).trans_lt X)
  have sx : S<‖x‖ := (le_max_right _ _).trans_lt X
  have H : g=ᶠ[𝓝 x] f := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).eventually_mem sx] with x hx
    exact E x hx
  refine ⟨(D.hasFDerivAt.congr_of_eventuallyEq H).differentiableAt,by rw [H.self_of_nhds];exact V,?_⟩
  intro i
  change |fderiv ℝ g x (endUnitAxis i)|≤_
  rw [H.fderiv_eq]
  exact P i

theorem norm_actual_rest_flat_double_column_contraction (i j:Ix4) :
    (∑ k:Ix4, ∑ l:Ix4, axisRead k (eAxis i)*originalRestFlatMetric k l*axisRead l (eAxis j)) =
      originalRestFlatMetric i j := by
  have E (i k:Ix4) : axisRead k (eAxis i)=(if k=i then 1 else 0) := rfl
  simp [E,ite_mul,mul_ite]

theorem norm_actual_same_metric_pull_relative_first_jet
    (J:SpaceTimeModel→SpaceTimeModel) (h:SpaceModel→SpaceTimeModel) (G:Cov2) (W:SpaceModel→FourMatrix)
    (b S:ℝ) (b0:0≤b)
    (DJ:∀x:SpaceModel,S<‖x‖→DifferentiableAt ℝ J (h x))
    (same:∀x:SpaceModel,S<‖x‖→G (J (h x))=W x)
    (fields:∀a d:Ix4,NormActualRestRelativeFirstJet (fun x=>W x a d) (originalRestFlatMetric a d) b)
    (jac:∀a i:Ix4,NormActualRestRelativeFirstJet
      (fun x=>axisRead a (fderiv ℝ J (h x) (eAxis i))) (axisRead a (eAxis i)) b) (i j:Ix4) :
    NormActualRestRelativeFirstJet (fun x=>actualCoordinatePull J G (h x) i j)
      (originalRestFlatMetric i j) b := by
  let A (x:SpaceModel) (k l:Ix4) := axisRead k (fderiv ℝ J (h x) (eAxis l))
  let K (k l:Ix4) := axisRead k (eAxis l)
  let P (x:SpaceModel) := ∑k:Ix4,∑l:Ix4,A x k i*W x k l*A x l j
  let P₀ := ∑k:Ix4,∑l:Ix4,K k i*originalRestFlatMetric k l*K l j
  have H : NormActualRestRelativeFirstJet P P₀ b := by
    apply norm_actual_rest_relative_first_jet_sum
    intro k _
    apply norm_actual_rest_relative_first_jet_sum
    intro l _
    exact norm_actual_rest_relative_first_jet_mul _ _ _ _ _ b0
      (norm_actual_rest_relative_first_jet_mul _ _ _ _ _ b0 (jac k i) (fields k l)) (jac l j)
  have η : P₀=originalRestFlatMetric i j := norm_actual_rest_flat_double_column_contraction i j
  rw [η] at H
  refine norm_actual_rest_relative_first_jet_of_same_far_germ P _ _ b S H ?_
  intro x X
  unfold actualCoordinatePull
  rw [same x X,Matrix.mul_apply]
  unfold P
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [Matrix.mul_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.transpose_apply,actual_axis_jacobian J (h x) (DJ x X),actual_axis_jacobian J (h x) (DJ x X)]
  rfl

end
end EMClassification
#print axioms EMClassification.norm_actual_rest_relative_first_jet_of_same_far_germ
#print axioms EMClassification.norm_actual_rest_flat_double_column_contraction
#print axioms EMClassification.norm_actual_same_metric_pull_relative_first_jet

