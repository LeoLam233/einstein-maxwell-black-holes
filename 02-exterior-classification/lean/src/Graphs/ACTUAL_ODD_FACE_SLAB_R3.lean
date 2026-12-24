import TOD4_GRAPH_ACTUAL_ODD_FACE_TEST_R2
import integration_tod3.SpinActualSpaceCubeVolume

/-! The true reflection face is null for the actual spatial
measure. The odd test vanishes to first order in its normal
coordinate with an explicit Lipschitz constant. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open EMClassification.Tod3.SpinCompactness
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraphFace_ae_nonzero_normal :
    ∀ᵐ x ∂(volume : Measure SpaceModel),x 0≠0 := by
  let C : Set CubePoint := (({0}:Set ℝ)×ˢ (univ : Set ℝ))×ˢ (univ : Set ℝ)
  have CM : MeasurableSet C := ((measurableSet_singleton _).prod MeasurableSet.univ).prod MeasurableSet.univ
  have zero : cubeLebesgue C=0 := by
    change (((volume : Measure ℝ).prod volume).prod volume) C=0
    unfold C
    rw [Measure.prod_prod, Measure.prod_prod, measure_singleton,zero_mul,zero_mul]
  apply ae_iff.mpr
  change (volume : Measure SpaceModel) {x|¬ x 0≠0}=0
  have E : {x : SpaceModel|¬x 0≠0}=actualSpaceCubeCL⁻¹' C := by
    ext x
    rw [mem_ofPred_eq,not_ne_iff,mem_preimage]
    simp only [C,mem_prod,mem_singleton_iff,mem_univ,and_true,(actual_spaceCube_linear_axes x).1]
  rw [E,actual_spaceCubeCL_preserves_volume.measure_preimage CM.nullMeasurableSet]
  exact zero

theorem actualGraphFace_distance_reflection (x : SpaceModel) :
    dist x (actualGraphFaceReflect x)=2*|x 0| := by
  have e : x-actualGraphFaceReflect x=((2:ℝ)*x 0) • endUnitAxis 0 := by
    apply PiLp.ext
    intro i
    change x i-actualGraphFaceReflect x i=(2*x 0)*endUnitAxis 0 i
    rw [actualGraphFaceReflect_slot]
    by_cases hi : i=0
    · subst i
      have hx : endUnitAxis 0 0=1 := by simp [endUnitAxis]
      rw [hx,mul_one,show actualGraphFaceSign 0= -1 by simp [actualGraphFaceSign]]
      ring
    · have hx : endUnitAxis 0 i=0 := by simp [endUnitAxis,Ne.symm hi]
      rw [hx,mul_zero,show actualGraphFaceSign i=1 by simp [actualGraphFaceSign,hi],one_mul,sub_self]
  rw [dist_eq_norm,e,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  rw [endUnitAxis_basis,(EuclideanSpace.basisFun Ix3 ℝ).orthonormal.norm_eq_one 0,mul_one]

theorem actualGraphFace_odd_test_linear_strip_price
    (ψ : SpaceModel→ℝ) (L : NNReal) (h : LipschitzWith L ψ)
    (x : SpaceModel) (ε : ℝ) (hε : 0<ε) (hx : |x 0|≤2*ε) :
    |ψ x-ψ (actualGraphFaceReflect x)|/ε≤4*(L:ℝ) := by
  have E := h.dist_le_mul x (actualGraphFaceReflect x)
  rw [Real.dist_eq,actualGraphFace_distance_reflection] at E
  apply (div_le_iff₀ hε).2
  have H := mul_le_mul_of_nonneg_left hx (show 0≤2*(L:ℝ) by positivity)
  nlinarith only [E,H]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraphFace_ae_nonzero_normal
#print axioms EMClassification.Tod4.actualGraphFace_distance_reflection
#print axioms EMClassification.Tod4.actualGraphFace_odd_test_linear_strip_price
