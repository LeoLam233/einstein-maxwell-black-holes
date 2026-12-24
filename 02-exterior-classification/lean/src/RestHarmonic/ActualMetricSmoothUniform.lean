import integration_tod3.RestActualTimelikeCoefficientDomain
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Basic

/-! Uniform local bounds are obtained from actual smooth
coefficient functions on a genuine finite-dimensional metric
ball. The same closed convex ball fixes the MVT constants. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Metric Filter Tod4
open scoped Topology BigOperators ContDiff Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

theorem rest_actual_finite_smooth_coefficients_uniform
    {I X : Type*} [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    (O : Set X) (hO : IsOpen O) (a : I→X→ℝ) (A : ∀ i,ContDiffOn ℝ ∞ (a i) O)
    (η : X) (hη : η∈O) :
    ∃ r>0,∃ K≥0,
      (closedBall η r ⊆ O) ∧
      (∀ i,∀ G ∈ closedBall η r,|a i G|≤K) ∧
      ∀ i,∀ G ∈ closedBall η r,∀ G' ∈ closedBall η r,|a i G-a i G'|≤K*‖G-G'‖ := by
  classical
  obtain ⟨R,R0,hr⟩ := Metric.isOpen_iff.mp hO η hη
  let r := R/2
  have r0 : 0<r := half_pos R0
  let U := closedBall η r
  have UO : U⊆O := (closedBall_subset_ball (half_lt_self R0)).trans hr
  have hU : IsCompact U := isCompact_closedBall _ _
  have D (i : I) (G : X) (hG : G∈U) : DifferentiableAt ℝ (a i) G :=
    (((A i) G (UO hG)).contDiffAt (hO.mem_nhds (UO hG))).differentiableAt
      (by simp)
  have V (i : I) : ContinuousOn (fun G=>|a i G|) U :=
    ((A i).continuousOn.mono UO).abs
  have V' (i : I) : ContinuousOn (fun G=>‖fderiv ℝ (a i) G‖) U := by
    exact (((A i).continuousOn_fderiv_of_isOpen hO (by simp)).mono UO).norm
  have Bt (i : I) : ∃ K≥0,∀ G∈U,|a i G|≤K ∧ ‖fderiv ℝ (a i) G‖≤K := by
    have E : BddAbove ((fun G=>|a i G|) '' U) := hU.bddAbove_image (V i)
    have F : BddAbove ((fun G=>‖fderiv ℝ (a i) G‖) '' U) := hU.bddAbove_image (V' i)
    obtain ⟨L,hL⟩ := E
    obtain ⟨J,hJ⟩ := F
    exact ⟨max 0 (max L J),le_max_left _ _,fun G hG=>
      ⟨(hL ⟨G,hG,rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _)),
       (hJ ⟨G,hG,rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩
  choose C C0 Cb using Bt
  let K := ∑ i,C i
  have K0 : 0≤K := Finset.sum_nonneg (fun i _=>C0 i)
  have Kb (i : I) : C i≤K := Finset.single_le_sum (fun i _=>C0 i) (Finset.mem_univ i)
  refine ⟨r,r0,K,K0,UO,fun i G hG=>(Cb i G hG).1.trans (Kb i),?_⟩
  intro i G hG G' hG'
  rw [←Real.norm_eq_abs]
  exact (convex_closedBall η r).norm_image_sub_le_of_norm_fderiv_le (D i)
    (fun y hy=>(Cb i y hy).2.trans (Kb i)) hG' hG

theorem rest_actual_eta_is_timelike : (ηLorentzFour : RestMetricMatrix)∈restTimelikeCoefficientDomain := by
  change ηLorentzFour.det<0 ∧ ηLorentzFour 0 0<0
  constructor
  · rw [ηLorentzFour_det]
    norm_num
  · norm_num [ηLorentzFour,Recovery.mpChartDiagonal,Matrix.diagonal_apply]

#print axioms rest_actual_finite_smooth_coefficients_uniform
#print axioms rest_actual_eta_is_timelike
end
end EMClassification.Tod3.RestHarmonic