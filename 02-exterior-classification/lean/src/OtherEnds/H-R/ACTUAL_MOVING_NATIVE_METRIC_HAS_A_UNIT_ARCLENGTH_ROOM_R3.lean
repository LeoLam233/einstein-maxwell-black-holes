import TOD6_OTHER_END_ACTUAL_NATIVE_ARCLENGTH_SPEED_HAS_LOCAL_SMOOTH_PRIMITIVE_R3
import TOD6_OTHER_END_ACTUAL_CORNER_ARCLENGTH_PRIMITIVE_INVERSE_R3
open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- On a full neighborhood, not only at its center, the signed curve can
be normalized to speed one in its moving actual bilinear metric. The
primitive and its inverse belong to this same parametrization. -/
theorem other_end_actual_native_regular_curve_has_moving_metric_unit_arclength_room
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (c : ℝ → X) (B : X → X →L[ℝ] X →L[ℝ] ℝ) (t : ℝ)
    (hc : ContDiffAt ℝ ∞ c t) :
    let m := fun u => Real.sqrt (B (c u) (deriv c u) (deriv c u))
    ContDiffAt ℝ ∞ m t → 0 < m t →
    ∃ F b : ℝ → ℝ, F t=0 ∧ b 0=t ∧ ContDiffAt ℝ ∞ F t ∧ ContDiffAt ℝ ∞ b 0 ∧
      (∀ᶠ u in 𝓝 t, HasDerivAt F (m u) u) ∧
      ∀ᶠ z in 𝓝 0, F (b z)=z ∧ HasDerivAt b (m (b z))⁻¹ z ∧
        ∃ v : X, HasDerivAt (c ∘ b) v z ∧ B (c (b z)) v v=1 := by
  intro m hm hpos
  obtain ⟨F,hF0,hFC,hDF⟩ := other_end_actual_native_speed_has_own_local_smooth_primitive m t hm
  obtain ⟨b,hb,hBC,hI,_⟩ :=
    other_end_actual_corner_arclength_primitive_has_true_inverse F t (m t) hFC hDF.self_of_nhds hpos
  rw [hF0] at hb hBC hI
  have hbt : Tendsto b (𝓝 0) (𝓝 t) := by
    have h := hBC.continuousAt.tendsto
    rw [hb] at h
    exact h
  have hc₁ : ContDiffAt ℝ 1 c t := hc.of_le (by simp)
  have hb₁ : ContDiffAt ℝ 1 b 0 := hBC.of_le (by simp)
  have hP : ∀ᶠ u in 𝓝 t, 0 < m u := hm.continuousAt (Ioi_mem_nhds hpos)
  refine ⟨F,b,hF0,hb,hFC,hBC,hDF,?_⟩
  filter_upwards [hbt.eventually hDF, hbt.eventually hP, hbt.eventually (hc₁.eventually (by decide)),
    hb₁.eventually (by decide), eventually_eventually_nhds.mpr hI] with z hFz hz hcz hbz hIz
  have hR : HasDerivAt (F ∘ b) 1 z := (hasDerivAt_id z).congr_of_eventuallyEq hIz
  have hbD := hbz.differentiableAt_one.hasDerivAt
  have eq : m (b z)*deriv b z = 1 := (hFz.comp z hbD).unique hR
  have de : deriv b z = (m (b z))⁻¹ := by
    apply (mul_left_cancel₀ hz.ne')
    rw [eq,mul_inv_cancel₀ hz.ne']
  have db : HasDerivAt b (m (b z))⁻¹ z := de ▸ hbD
  let u := deriv c (b z)
  have hU : HasDerivAt c u (b z) := hcz.differentiableAt_one.hasDerivAt
  have hsq : m (b z) * m (b z) = B (c (b z)) u u :=
    Real.mul_self_sqrt (Real.sqrt_pos.mp hz).le
  refine ⟨hIz.self_of_nhds,db,(m (b z))⁻¹ • u,hU.scomp z db,?_⟩
  simp only [map_smul,smul_apply,smul_eq_mul]
  rw [←hsq]
  field_simp [hz.ne']

end
end EMClassification
#print axioms EMClassification.other_end_actual_native_regular_curve_has_moving_metric_unit_arclength_room
