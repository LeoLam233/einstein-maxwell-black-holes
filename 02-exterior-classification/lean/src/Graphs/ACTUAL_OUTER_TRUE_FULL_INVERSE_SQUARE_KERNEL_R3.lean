import TOD4_GRAPH_ACTUAL_OUTER_HEIGHT_KERNEL_R5
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The actual full inverse-square singularity agrees with the
already bounded near and far pieces almost everywhere. The
physical unit sphere separating the two pieces is Haar-null. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology
noncomputable section

theorem actualOuterHeight_exact_same_full_inverse_square_is_near_far_ae
    (x : SpaceModel) :
    (fun y : SpaceModel=>((‖y-x‖)^2)⁻¹)=ᵐ[(volume : Measure SpaceModel)]
      (fun y=>graphRadialNear ‖y-x‖+graphRadialFar ‖y-x‖) := by
  have S : (volume : Measure SpaceModel) (sphere x 1)=0 :=
    Measure.addHaar_sphere_of_ne_zero volume x one_ne_zero
  have E : ∀ᵐ y ∂(volume : Measure SpaceModel),‖y-x‖≠1 := ae_iff.mpr (by
    have Q : {y : SpaceModel | ¬‖y-x‖≠1}=sphere x 1 := by
      ext y
      change (¬‖y-x‖≠1) ↔ dist y x=1
      rw [dist_eq_norm,not_not]
    rwa [Q])
  filter_upwards [E] with y Y
  let d := ‖y-x‖
  have d0 : 0≤d := norm_nonneg _
  change (d^2)⁻¹=graphRadialNear d+graphRadialFar d
  rcases eq_or_lt_of_le d0 with Z|A
  · rw [←Z]
    norm_num [graphRadialNear,graphRadialFar]
  · rcases lt_or_gt_of_ne Y with H|H
    · have M : d∈Ioo (0:ℝ) 1 := ⟨A,H⟩
      have N : d∉Ioi (1:ℝ) := not_lt_of_ge H.le
      rw [graphRadialNear,graphRadialFar,indicator_of_mem M,indicator_of_notMem N,add_zero]
    · have M : d∉Ioo (0:ℝ) 1 := fun Y=>H.not_ge Y.2.le
      have N : d∈Ioi (1:ℝ) := H
      rw [graphRadialNear,graphRadialFar,indicator_of_notMem M,indicator_of_mem N,zero_add,
        show (-2:ℝ)= -(2:ℝ) by norm_num,Real.rpow_neg d0,Real.rpow_two]

theorem actualOuterHeight_actual_full_inverse_square_times_same_L2_gradient_integrable
    (g : SpaceModel→ℝ) (G : MemLp g 2 volume) (M : ℝ)
    (H : ∀ y,|g y|≤M) (x : SpaceModel) :
    Integrable (fun y=>((‖y-x‖)^2)⁻¹*|g y|) := by
  let N := fun y : SpaceModel=>graphRadialNear ‖y-x‖
  let F := fun y : SpaceModel=>graphRadialFar ‖y-x‖
  let mp : MeasurePreserving (fun y : SpaceModel=>y-x) (volume : Measure SpaceModel) volume := by
    simpa only [sub_eq_add_neg] using (measurePreserving_add_right
      (volume : Measure SpaceModel) (-x))
  have emb : MeasurableEmbedding (fun y : SpaceModel=>y-x) := by
    let L : SpaceModel ≃ᵐ SpaceModel := MeasurableEquiv.addRight (-x)
    have E : (fun y : SpaceModel=>y-x)=(L : SpaceModel→SpaceModel) := by
      funext y
      exact sub_eq_add_neg y x
    rw [E]
    exact L.measurableEmbedding
  have NI : Integrable N := (mp.integrable_comp_emb emb).mpr graphRadialNear_integrable_exact.1
  have Fs : Integrable (fun y=>F y^2) := by
    simp_rw [F,graphRadialFar_sq]
    exact (mp.integrable_comp_emb emb).mpr graphRadialFarSq_integrable_exact.1
  have Fm : AEStronglyMeasurable F volume := by
    have f : Measurable graphRadialFar := (measurable_id.pow_const (-2:ℝ)).indicator measurableSet_Ioi
    exact (f.comp (measurable_id.sub measurable_const).norm).aestronglyMeasurable
  have Fp : MemLp F 2 volume := (memLp_two_iff_integrable_sq Fm).mpr Fs
  have Gp : MemLp (fun y=>|g y|) 2 volume := by simpa only [Real.norm_eq_abs] using G.norm
  have NN (y : SpaceModel) : 0≤N y :=
    indicator_nonneg (fun r _=>inv_nonneg.mpr (sq_nonneg r)) _
  have I₁ : Integrable (fun y=>N y*|g y|) :=
    (NI.const_mul M).mono' (NI.aestronglyMeasurable.mul Gp.aestronglyMeasurable)
      (Eventually.of_forall fun y=>by
        rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (NN y) (abs_nonneg _)),mul_comm M]
        exact mul_le_mul_of_nonneg_left (H y) (NN y))
  let E := Fp.toLp F
  let P := Gp.toLp (fun y=>|g y|)
  have I₂ : Integrable (fun y=>F y*|g y|) := by
    have I : Integrable (fun y : SpaceModel=>inner ℝ (E y) (P y)) volume :=
      MeasureTheory.L2.integrable_inner (𝕜:=ℝ) E P
    apply I.congr
    filter_upwards [MemLp.coeFn_toLp Fp,MemLp.coeFn_toLp Gp] with y Fy Gy
    rw [Fy,Gy,Real.inner_apply,mul_comm]
  apply (I₁.add I₂).congr
  filter_upwards [actualOuterHeight_exact_same_full_inverse_square_is_near_far_ae x] with y Y
  change N y*|g y|+F y*|g y|=((‖y-x‖)^2)⁻¹*|g y|
  rw [←add_mul,Y]

theorem actualOuterHeight_actual_full_inverse_square_same_pointwise_uniform_bound
    (g : SpaceModel→ℝ) (G : MemLp g 2 volume) (M : ℝ) (M0 : 0≤M)
    (H : ∀ y,|g y|≤M) (x : SpaceModel) :
    (∫ y,((‖y-x‖)^2)⁻¹*|g y|)≤
      M*graphUnitAreaPrice+Real.sqrt graphUnitAreaPrice*Real.sqrt (∫ y,g y^2) := by
  have E : (fun y=>((‖y-x‖)^2)⁻¹*|g y|)=ᵐ[(volume : Measure SpaceModel)]
      (fun y=>(graphRadialNear ‖y-x‖+graphRadialFar ‖y-x‖)*|g y|) :=
    (actualOuterHeight_exact_same_full_inverse_square_is_near_far_ae x).mono
      (fun y Y=>congrArg (fun r : ℝ=>r*|g y|) Y)
  rw [integral_congr_ae E]
  exact actualOuterHeight_kernel_pointwise g G M M0 H x

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualOuterHeight_exact_same_full_inverse_square_is_near_far_ae
#print axioms EMClassification.Tod4.actualOuterHeight_actual_full_inverse_square_times_same_L2_gradient_integrable
#print axioms EMClassification.Tod4.actualOuterHeight_actual_full_inverse_square_same_pointwise_uniform_bound
