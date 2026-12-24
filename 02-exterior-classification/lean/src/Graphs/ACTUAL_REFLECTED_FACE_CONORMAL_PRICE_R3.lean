import TOD4_GRAPH_ACTUAL_COMPARISON_SPHERES_R2
import TOD4_GRAPH_APPENDIX_DENSE_SAME_DIRECTIONAL_LIMIT_R2

/-! C30R L4323–34 on the genuine regular comparison collar:
a zero reflected trace annihilates the original angular slopes,
then the boost/rotation contraction of the same unnormalized
conormal is O(x^α), including at angular zeros. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators
noncomputable section

theorem actualGraph_zero_face_same_tangent_derivative
    (w : SpaceModel→ℝ) (a e : SpaceModel) (h : DifferentiableAt ℝ w a)
    (trace : (fun t : ℝ=>w (a+t • e))=ᶠ[𝓝 0] (fun _ : ℝ=>(0:ℝ))) :
    fderiv ℝ w a e=0 := by
  let L : ℝ→L[ℝ]SpaceModel := (ContinuousLinearMap.id ℝ ℝ).smulRight e
  have J : HasFDerivAt (fun t : ℝ=>a+t • e) L (0:ℝ) := L.hasFDerivAt.const_add a
  have h' : HasFDerivAt w (fderiv ℝ w a) (a+(0:ℝ) • e) := by simpa using h.hasFDerivAt
  have D := (h'.comp (0:ℝ) J).hasDerivAt
  have D' : HasDerivAt (fun t : ℝ=>w (a+t • e)) (fderiv ℝ w a e) 0 :=
    by simpa only [ContinuousLinearMap.comp_apply,L,ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply,one_smul,Function.comp_def] using D
  have zero := (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq trace
  exact D'.unique zero

theorem actualGraph_reflected_angular_Holder_trace
    (w : SpaceModel→ℝ) (p a e : SpaceModel) (h : DifferentiableAt ℝ w a)
    (trace : (fun t : ℝ=>w (a+t • e))=ᶠ[𝓝 0] (fun _ : ℝ=>(0:ℝ)))
    (C α x : ℝ) (hx : ‖p-a‖=x)
    (hH : |fderiv ℝ w p e-fderiv ℝ w a e|≤C*‖p-a‖^α) :
    |fderiv ℝ w p e|≤C*x^α := by
  simpa only [actualGraph_zero_face_same_tangent_derivative w a e h trace,sub_zero,hx] using hH

theorem actualGraph_corotating_same_conormal_face_price
    (κ Ω w wₓ u₁ u₂ z₁ z₂ r α T L H Z : ℝ) (hr : 0≤r) (hr₁ : r≤1)
    (hα : 0<α) (hα₁ : α≤1) (hT : 0≤T) (hL : 0≤L) (hH : 0≤H) (_hZ : 0≤Z)
    (hw : |w|≤T*r) (hX : |wₓ|≤L)
    (hU₁ : |u₁|≤H*r^α) (hU₂ : |u₂|≤H*r^α)
    (hZ₁ : |z₁|≤Z) (hZ₂ : |z₂|≤Z) :
    |κ*(r-w*wₓ)-Ω*(u₁*z₁+u₂*z₂)|≤
      (|κ| *(1+T*L)+2*|Ω| *H*Z)*r^α := by
  have rpow : r≤r^α := by
    by_cases hz : r=0
    · rw [hz,Real.zero_rpow hα.ne']
    · have h := Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne hr (Ne.symm hz)) hr₁ hα₁
      simpa only [Real.rpow_one] using h
  have X : |r-w*wₓ|≤(1+T*L)*r := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg hr,abs_mul]
    exact (add_le_add le_rfl (mul_le_mul hw hX (abs_nonneg _) (mul_nonneg hT hr))).trans_eq (by ring)
  have Y : |u₁*z₁+u₂*z₂|≤2*H*Z*r^α := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have n := mul_nonneg hH (Real.rpow_nonneg hr α)
    exact (add_le_add (mul_le_mul hU₁ hZ₁ (abs_nonneg _) n)
      (mul_le_mul hU₂ hZ₂ (abs_nonneg _) n)).trans_eq (by ring)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  have X' := X.trans (mul_le_mul_of_nonneg_left rpow (by positivity : 0≤1+T*L))
  have Y' := (add_le_add (mul_le_mul_of_nonneg_left X' (abs_nonneg κ))
    (mul_le_mul_of_nonneg_left Y (abs_nonneg Ω)))
  exact Y'.trans_eq (by ring)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_zero_face_same_tangent_derivative
#print axioms EMClassification.Tod4.actualGraph_reflected_angular_Holder_trace
#print axioms EMClassification.Tod4.actualGraph_corotating_same_conormal_face_price
