import TOD4_GRAPH_OUTER_HEIGHT_RADIAL_R3
import TOD4_GRAPH_ACTUAL_H2_SCALAR_SOURCE_FIRST_ORDER

/-! The absolute pointwise height kernel is estimated at every
translated observation point. The near/core first power and the
far/tail second power are precisely the actual previously verified
whole-space radial integrals. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology ENNReal
noncomputable section

def graphRadialFar (r : ℝ) : ℝ := (Ioi (1:ℝ)).indicator (fun r=>r^(-2:ℝ)) r

theorem graphRadialFar_sq (r : ℝ) : (graphRadialFar r)^2=graphRadialFarSq r := by
  by_cases h : r∈Ioi (1:ℝ)
  · rw [graphRadialFar,graphRadialFarSq,Set.indicator_of_mem h,Set.indicator_of_mem h]
    have hr : 0<r := zero_lt_one.trans h
    rw [←Real.rpow_natCast,←Real.rpow_mul hr.le]
    congr 1
    norm_num
  · simp only [graphRadialFar,graphRadialFarSq,Set.indicator_of_notMem h,zero_pow (by decide : 2≠0)]

theorem actualOuterHeight_kernel_pointwise
    (g : SpaceModel→ℝ) (hg : MemLp g 2 volume)
    (L : ℝ) (_hL : 0≤L) (hTop : ∀ x,|g x|≤L)
    (x : SpaceModel) :
    (∫ y,(graphRadialNear ‖y-x‖+graphRadialFar ‖y-x‖)*|g y|) ≤
      L*graphUnitAreaPrice+Real.sqrt graphUnitAreaPrice*Real.sqrt (∫ y,g y^2) := by
  let N := fun y : SpaceModel=>graphRadialNear ‖y-x‖
  let F := fun y : SpaceModel=>graphRadialFar ‖y-x‖
  have hMP : MeasurePreserving (fun y : SpaceModel=>y-x) (volume : Measure SpaceModel) volume := by
    simpa only [sub_eq_add_neg] using (measurePreserving_add_right
      (volume : Measure SpaceModel) (-x))
  have hEmb : MeasurableEmbedding (fun y : SpaceModel=>y-x) := by
    let L : SpaceModel ≃ᵐ SpaceModel := MeasurableEquiv.addRight (-x)
    have hEq : (fun y : SpaceModel=>y-x)=(L : SpaceModel→SpaceModel) := by
      funext y
      change y-x=y+(-x)
      exact sub_eq_add_neg y x
    rw [hEq]
    exact L.measurableEmbedding
  have hEqNear : (∫ y,N y)=graphUnitAreaPrice := by
    have hT := integral_add_right_eq_self (μ:=(volume : Measure SpaceModel))
      (fun y =>graphRadialNear ‖y‖) (-x)
    simpa only [N,sub_eq_add_neg,graphRadialNear_integrable_exact.2] using hT
  have hEqFar : (∫ y,F y^2)=graphUnitAreaPrice := by
    simp_rw [F,graphRadialFar_sq,sub_eq_add_neg]
    rw [integral_add_right_eq_self (μ:=(volume : Measure SpaceModel))
      (fun y =>graphRadialFarSq ‖y‖) (-x),graphRadialFarSq_integrable_exact.2]
  have hN : Integrable N :=
    (hMP.integrable_comp_emb hEmb).mpr graphRadialNear_integrable_exact.1
  have hF₂ : Integrable (fun y=>F y^2) := by
    simp_rw [F,graphRadialFar_sq]
    exact (hMP.integrable_comp_emb hEmb).mpr graphRadialFarSq_integrable_exact.1
  have hFm : AEStronglyMeasurable F volume := by
    have hm : Measurable graphRadialFar :=
      (measurable_id.pow_const (-2:ℝ)).indicator measurableSet_Ioi
    exact (hm.comp (measurable_id.sub measurable_const).norm).aestronglyMeasurable
  have hF : MemLp F 2 volume := (memLp_two_iff_integrable_sq hFm).mpr hF₂
  have hgAbs : MemLp (fun y=>|g y|) 2 volume := by
    simpa only [Real.norm_eq_abs] using hg.norm
  let E := hF.toLp F
  let P := hgAbs.toLp (fun y=>|g y|)
  have hL2Inner : inner ℝ E P = ∫ y,F y*|g y| := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp hF,MemLp.coeFn_toLp hgAbs] with y h₁ h₂
    rw [h₁,h₂,Real.inner_apply,mul_comm]
  have hIF : Integrable (fun y=>F y*|g y|) := by
    have h : Integrable (fun y : SpaceModel => inner ℝ (E y) (P y)) (volume : Measure SpaceModel) :=
      MeasureTheory.L2.integrable_inner (𝕜:=ℝ) E P
    apply h.congr
    filter_upwards [MemLp.coeFn_toLp hF,MemLp.coeFn_toLp hgAbs] with y h₁ h₂
    rw [h₁,h₂,Real.inner_apply,mul_comm]
  have hNear_nonnegative (y : SpaceModel) : 0≤N y := by
    exact indicator_nonneg (fun r _=>inv_nonneg.mpr (sq_nonneg r)) _
  have hNear : Integrable (fun y=>N y*|g y|) :=
    (hN.const_mul L).mono' (hN.aestronglyMeasurable.mul hgAbs.aestronglyMeasurable) (Eventually.of_forall fun y=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hNear_nonnegative y) (abs_nonneg _)),mul_comm L]
      exact mul_le_mul_of_nonneg_left (hTop y) (hNear_nonnegative y))
  have hNprice : (∫ y,N y*|g y|)≤L*graphUnitAreaPrice := by
    have h := integral_mono hNear (hN.const_mul L)
      (fun y=>by rw [mul_comm L]; exact mul_le_mul_of_nonneg_left (hTop y) (hNear_nonnegative y))
    rw [integral_const_mul,hEqNear] at h
    exact h
  have hEprice : ‖E‖=Real.sqrt graphUnitAreaPrice := by
    rw [←hEqFar,←graphActualRealL2_square F hF,Real.sqrt_sq (norm_nonneg _)]
  have hPprice : ‖P‖=Real.sqrt (∫ y,g y^2) := by
    rw [←show (∫ y,|g y|^2)=(∫ y,g y^2) by simp only [sq_abs],
      ←graphActualRealL2_square _ hgAbs,Real.sqrt_sq (norm_nonneg _)]
  have hFprice : (∫ y,F y*|g y|)≤Real.sqrt graphUnitAreaPrice*Real.sqrt (∫ y,g y^2) := by
    rw [←hL2Inner,←hEprice,←hPprice]
    exact real_inner_le_norm _ _
  change (∫ y,(N y+F y)*|g y|)≤_
  simp_rw [add_mul]
  have hA : (∫ y,N y*|g y|+F y*|g y|)=(∫ y,N y*|g y|)+(∫ y,F y*|g y|) :=
    integral_add hNear hIF
  rw [hA]
  exact add_le_add hNprice hFprice

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.graphRadialFar_sq
#print axioms EMClassification.Tod4.actualOuterHeight_kernel_pointwise