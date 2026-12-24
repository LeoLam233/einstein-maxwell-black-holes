import TOD4_GRAPH_APPENDIX_ACTUAL_READ_C1_SLOPES_R4
import TOD4_GRAPH_APPENDIX_ACTUAL_ORIGINAL_H2_R2
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Upgrade the actual original pair of receipts (true C¹
slopes and nine original L² dual slots) to the same full
weak H² graph chart which the normalized Schauder step uses. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff ENNReal
noncomputable section

theorem actualGraph_ball_has_finite_native_restriction (z : SpaceModel) (R : ℝ) :
    IsFiniteMeasure ((volume : Measure SpaceModel).restrict (ball z R)) :=
  ⟨by rw [Measure.restrict_apply_univ]
      exact (measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall z R).measure_lt_top⟩

set_option maxHeartbeats 1250000 in
theorem actualGraph_material_ball_C1_and_H2_slots
    (z : SpaceModel) (R : ℝ) (hR : 0<R) (u : SpaceModel→ℝ) (L : NNReal)
    (hu : LipschitzWith L u) (α C : ℝ) (hα : 0<α) (V : SpaceModel→Ix3→ℝ)
    (D : ∀ x∈ball z (R/2),HasFDerivAt u (actualGraphDerivativeAssemble V x) x)
    (Q : ∀ x∈ball z (R/2),∀ y∈ball z (R/2),∀ j : Ix3,|V x j-V y j|≤C*(dist x y)^α) :
    let Ω : Opens SpaceModel := ⟨ball z (R/8),isOpen_ball⟩
    let μ := (volume : Measure SpaceModel).restrict Ω
    ∀ W : Ix3→Ix3→Lp ℝ 2 μ,
    (∀ i j φ,SmoothLocalTest Ω φ→
      (∫ x,φ x*W i j x ∂μ)=-(∫ x,chartDirectional (endUnitAxis i) φ x*
        fderiv ℝ u x (endUnitAxis j))) →
    let v := fun j x=>fderiv ℝ u x (endUnitAxis j)
    let w := fun i j x=>W i j x
    ContDiffOn ℝ 1 u Ω ∧
    MemLp u 2 μ ∧ (∀ j,MemLp (v j) 2 μ) ∧ (∀ i j,MemLp (w i j) 2 μ) ∧
    (∀ j,TestedWeakDerivative volume Ω (endUnitAxis j) u (v j)) ∧
    ∀ i j,TestedWeakDerivative volume Ω (endUnitAxis i) (v j) (w i j) := by
  intro Ω μ W T v w
  let O : Opens SpaceModel := ⟨ball z (R/2),isOpen_ball⟩
  let _ : IsFiniteMeasure μ := actualGraph_ball_has_finite_native_restriction z (R/8)
  have inc : (Ω : Set SpaceModel)⊆O := ball_subset_ball (by linarith only [hR])
  obtain ⟨uC,_,_,F⟩ := actualGraph_assembled_local_C1_Holder_reads O u V α C hα D Q
  have uI : MemLp u 2 μ := by
    apply MemLp.of_bound hu.continuous.aestronglyMeasurable (|u z|+(L:ℝ)*(R/8))
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    have d := hu.dist_le_mul x z
    rw [Real.dist_eq] at d
    have b : dist x z≤R/8 := (mem_ball.1 hx).le
    have A := (abs_add_le (u x-u z) (u z)).trans (add_le_add d le_rfl)
    rw [sub_add_cancel] at A
    rw [Real.norm_eq_abs]
    have B := mul_le_mul_of_nonneg_left b L.coe_nonneg
    linarith only [A,B]
  have vI (j : Ix3) : MemLp (v j) 2 μ := by
    apply MemLp.of_bound (measurable_fderiv_apply_const ℝ u (endUnitAxis j)).aestronglyMeasurable (L:ℝ)
    exact Eventually.of_forall (fun x=>by
      have h : ‖endUnitAxis j‖=1 := by
        rw [endUnitAxis_basis]
        exact (EuclideanSpace.basisFun Ix3 ℝ).orthonormal.norm_eq_one j
      exact (ContinuousLinearMap.le_opNorm (fderiv ℝ u x) (endUnitAxis j)).trans (by
        rw [h,mul_one]
        exact norm_fderiv_le_of_lipschitz ℝ hu))
  have d' (j : Ix3) : TestedWeakDerivative volume Ω (endUnitAxis j) u (v j) :=
    fun φ hφ=>F j φ ⟨hφ.1,hφ.2.1,hφ.2.2.trans inc⟩
  have w' (i j : Ix3) : TestedWeakDerivative volume Ω (endUnitAxis i) (v j) (w i j) := by
    intro φ hφ
    rw [←tested_integral_restrict_to_chart hφ (w i j)]
    exact T i j φ hφ
  exact ⟨uC.mono inc,uI,vI,fun i j=>Lp.memLp (W i j),d',w'⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_ball_has_finite_native_restriction
#print axioms EMClassification.Tod4.actualGraph_material_ball_C1_and_H2_slots
