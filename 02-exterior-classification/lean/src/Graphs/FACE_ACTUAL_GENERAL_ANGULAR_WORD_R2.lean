import TOD4_GRAPH_FACE_ACTUAL_ANGULAR_HOMOGENEITY_R4

/-! Each actual ambient coordinate differentiation of the switch costs
exactly one radial power, uniformly in both tangential coordinates.
The constant is the supremum on the physical unit normal circle. -/
namespace EMClassification.Tod4
open Set Filter Function Metric TopologicalSpace
open scoped Topology ContDiff BigOperators
noncomputable section

variable (χ : SpaceTimeModel→ℝ)
  (project : ∀ x,χ (actualFaceNormalProjection x)=χ x)
  (scaleχ : ∀ r:ℝ,0<r→∀ x,χ (r • x)=χ x)
  (smoothχ : ContDiffOn ℝ ∞ χ actualFacePositiveNormalSet)

def actualFaceGeneralAngularWord (I : List Ix4) : SpaceTimeModel→ℝ :=
  actualFaceAxisWord actualFaceAmbientAxis I χ

private theorem actualFaceGeneralAngular_project_coeff_bound (I : List Ix4) :
    |(I.map (fun i=>if i=0 ∨ i=1 then (1:ℝ) else 0)).prod|≤1 := by
  induction I with
  | nil => simp
  | cons i I ih =>
    by_cases h : i=0 ∨ i=1
    · simpa only [List.map_cons,List.prod_cons,h,ite_true,one_mul] using ih
    · simp only [List.map_cons,List.prod_cons,h,ite_false,zero_mul,abs_zero,zero_le_one]

include project smoothχ in
theorem actualFaceGeneralAngularWord_project_read (I : List Ix4) (x : SpaceTimeModel)
    (hx : 0<actualGraphNormalRadius x) :
    |actualFaceGeneralAngularWord χ I x|≤|actualFaceGeneralAngularWord χ I (actualFaceNormalProjection x)| := by
  let q := fun (i : Ix4)=>if i=0 ∨ i=1 then (1:ℝ) else 0
  have e : χ=ᶠ[𝓝 x]
      (fun y=>1*χ (actualFaceNormalProjection y)) :=
    Eventually.of_forall (fun y=>by
      change χ y=1*χ (actualFaceNormalProjection y)
      rw [one_mul,project])
  have hP : actualFaceNormalProjection x∈actualFacePositiveNormalSet := by
    change 0<actualGraphNormalRadius (actualFaceNormalProjection x)
    rw [actualFaceNormalRadius_projection]
    exact hx
  have H := actualFace_axisWord_scaling_diagonal actualFaceAmbientAxis I χ 1
    actualFaceNormalProjection q actualFaceNormalProjection_axis actualFacePositiveNormalSet
    smoothχ hP
  change |actualFaceAxisWord actualFaceAmbientAxis I χ x|≤_
  have hh : actualFaceAxisWord actualFaceAmbientAxis I χ x=
      1*(I.map q).prod*actualFaceGeneralAngularWord χ I (actualFaceNormalProjection x) :=
    ((actualFace_axisWord_germ_congr actualFaceAmbientAxis I e).self_of_nhds).trans H
  rw [hh,one_mul,abs_mul]
  exact (mul_le_mul_of_nonneg_right (actualFaceGeneralAngular_project_coeff_bound I) (abs_nonneg _)).trans_eq (one_mul _)

include scaleχ smoothχ in
theorem actualFaceGeneralAngularWord_scale_read (I : List Ix4) (r : ℝ) (hr : 0<r) (x : SpaceTimeModel)
    (hx : 0<actualGraphNormalRadius x) :
    actualFaceGeneralAngularWord χ I x=r^I.length*actualFaceGeneralAngularWord χ I (r • x) := by
  let A : SpaceTimeModel→L[ℝ]SpaceTimeModel := r • ContinuousLinearMap.id ℝ SpaceTimeModel
  have e : χ=ᶠ[𝓝 x]
      (fun y=>1*χ (A y)) :=
    Eventually.of_forall (fun y=>by
      change χ y=1*χ (r • y)
      rw [one_mul,scaleχ r hr y])
  have hA : A x∈actualFacePositiveNormalSet := by
    change 0<actualGraphNormalRadius (r • x)
    rw [actualFaceNormalRadius_smul r hr.le]
    exact mul_pos hr hx
  have H := actualFace_axisWord_scaling_diagonal actualFaceAmbientAxis I χ 1
    A (fun _=>r) (fun _=>rfl) actualFacePositiveNormalSet smoothχ hA
  have T : (I.map (fun _=>r)).prod=r^I.length := by
    clear H
    induction I with
    | nil => simp
    | cons i I ih => simp only [List.map_cons,List.prod_cons,List.length_cons,ih,pow_succ']
  change actualFaceAxisWord actualFaceAmbientAxis I χ x=_
  have hh : actualFaceAxisWord actualFaceAmbientAxis I χ x=
      1*(I.map (fun _=>r)).prod*actualFaceGeneralAngularWord χ I (r • x) :=
    ((actualFace_axisWord_germ_congr actualFaceAmbientAxis I e).self_of_nhds).trans H
  rw [hh,one_mul,T]

include project scaleχ smoothχ in
set_option maxHeartbeats 950000 in
theorem actualFaceGeneralAngularWord_uniform_radial_price (I : List Ix4) :
    ∃ C≥0,∀ x : SpaceTimeModel,0<actualGraphNormalRadius x→
      |actualFaceGeneralAngularWord χ I x|≤C/(actualGraphNormalRadius x)^I.length := by
  let K := sphere (0:SpaceTimeModel) 1 ∩ actualGraphNormalRadius ⁻¹' ({1}:Set ℝ)
  have k : IsCompact K := (isCompact_sphere _ _).inter_right
    (isClosed_singleton.preimage actualFaceNormalRadius_continuous)
  have ko : K⊆actualFacePositiveNormalSet := by
    intro x hx
    change 0<actualGraphNormalRadius x
    have e : actualGraphNormalRadius x=1 := hx.2
    rw [e]
    norm_num
  have f : ContinuousOn (fun x=>|actualFaceGeneralAngularWord χ I x|) K :=
    ((actualFace_actualAxisWord_is_smooth actualFaceAmbientAxis I actualFacePositiveNormalSet
      χ smoothχ).continuousOn.mono ko).abs
  obtain ⟨B,hB⟩ := k.bddAbove_image f
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro x hx
  let r := actualGraphNormalRadius x
  let w := r⁻¹ • actualFaceNormalProjection x
  have rp : 0<r := hx
  have aw : actualGraphNormalRadius w=1 := by
    change actualGraphNormalRadius (r⁻¹ • actualFaceNormalProjection x)=1
    rw [actualFaceNormalRadius_smul _ (inv_nonneg.mpr rp.le),actualFaceNormalRadius_projection]
    exact inv_mul_cancel₀ rp.ne'
  have nw : ‖w‖=1 := by
    change ‖r⁻¹ • actualFaceNormalProjection x‖=1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rp),actualFaceNormalProjection_norm]
    exact inv_mul_cancel₀ rp.ne'
  have wK : w∈K := ⟨by rw [mem_sphere,dist_zero_right,nw],aw⟩
  have a : r • w=actualFaceNormalProjection x := by
    change r • (r⁻¹ • actualFaceNormalProjection x)=_
    rw [smul_smul,mul_inv_cancel₀ rp.ne',one_smul]
  have pw : |actualFaceGeneralAngularWord χ I w|≤max B 0 :=
    (hB (mem_image_of_mem _ wK)).trans (le_max_left _ _)
  have scale := congrArg abs (actualFaceGeneralAngularWord_scale_read χ scaleχ smoothχ I r rp w (by rw [aw]; norm_num))
  rw [a,abs_mul,abs_of_pos (pow_pos rp _)] at scale
  refine (actualFaceGeneralAngularWord_project_read χ project smoothχ I x hx).trans ?_
  apply (le_div_iff₀ (pow_pos rp _)).mpr
  rwa [mul_comm,←scale]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFaceGeneralAngularWord_project_read
#print axioms EMClassification.Tod4.actualFaceGeneralAngularWord_scale_read
#print axioms EMClassification.Tod4.actualFaceGeneralAngularWord_uniform_radial_price
