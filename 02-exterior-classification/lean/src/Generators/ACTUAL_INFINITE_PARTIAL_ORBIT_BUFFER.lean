import TOD6_HORIZON_GENERATOR_ACTUAL_SLICE_BEFORE_CONTACT_SCREEN_CAP_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_INFINITE_BRANCH_SCREEN_INTEGRAL_R4
import TOD6_HORIZON_GENERATOR_RECIPROCAL_INFINITE_TIME_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_CONTINUOUS_CLAMP_GERM

open Set Function MeasureTheory
namespace EMClassification

/-- The same true infinite-affine trajectory remains in the fixed
    screen and height buffer before central contact. This is a bound
    on a partial actual orbit, not an assumption of all-time existence. -/
theorem horizon_actual_infinite_partial_orbit_screen_height_buffer
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (u du : ℝ → ℝ) (β : ℝ → B) (e : B) (he : ‖e‖ = 1)
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) (C m : ℝ) (hC : 0 ≤ C) (hm : 0 < m)
    (hβ₀ : β t₀ = m • e)
    (hU : ∀ t ∈ Ioo a b, 0 < u t)
    (hD : ∀ t ∈ Ioo a b, HasDerivAt u (du t) t ∧ HasDerivAt β ((-u t) • e) t)
    (hI : ∀ t ∈ Ioo a b, -C*(u t)^2 ≤ du t)
    (hNo : ∀ t ∈ Ioo a b, β t ≠ 0) :
    ∀ t ∈ Ico t₀ b, ‖β t‖ ≤ m ∧ u t₀/(1+C*u t₀*(b-t₀)) ≤ u t := by
  intro t ht
  have hDom : Icc t₀ t ⊆ Ioo a b := fun s hs =>
    ⟨ht₀.1.trans_le hs.1,hs.2.trans_lt ht.2⟩
  have hUcont : ContinuousOn u (Icc t₀ t) :=
    fun z hz => (hD z (hDom hz)).1.continuousAt.continuousWithinAt
  obtain ⟨U,hUC,hEq,_⟩ := horizon_actually_same_germ_continuous_clamp u ht.1 hUcont
  have hβC : ContinuousOn β (Icc t₀ t) :=
    fun z hz => (hD z (hDom hz)).2.continuousAt.continuousWithinAt
  have hBD (z : ℝ) (hz : z ∈ Ico t₀ t) : HasDerivAt β ((-U z) • e) z := by
    rw [hEq ⟨hz.1,hz.2.le⟩]
    exact (hD z (hDom ⟨hz.1,hz.2.le⟩)).2
  let R := fun z => m - ∫ s in t₀..z, U s
  have hR (z : ℝ) : HasDerivAt R (-U z) z := by
    exact (intervalIntegral.integral_hasDerivAt_right
      (hUC.intervalIntegrable t₀ z)
      (hUC.continuousOn.stronglyMeasurableAtFilter isOpen_univ z (by simp))
      hUC.continuousAt).const_sub m
  have hRC : Continuous R := continuous_iff_continuousAt.mpr fun z => (hR z).continuousAt
  have hR₀ : R t₀ = m := by simp [R]
  have hRup (z : ℝ) (hz : z ∈ Icc t₀ t) : R z ≤ m := by
    apply sub_le_self
    apply intervalIntegral.integral_nonneg hz.1
    intro y hy
    rw [hEq ⟨hy.1,hy.2.trans hz.2⟩]
    exact (hU y (hDom ⟨hy.1,hy.2.trans hz.2⟩)).le
  have hSame := horizon_actual_infinite_branch_screen_integral e t₀ t m ht.1 U hUC β hβC hβ₀ hBD
  have hScreen := horizon_actual_slice_before_contact_screen_cap e he β R ht.1 hm hRC.continuousOn hR₀ hRup
    hSame (fun z hz => hNo z (hDom hz))
  have hLo := horizon_generator_infinite_time_height_floor u du t₀ t C ht.1 hC
    (fun z hz => hU z (hDom hz)) (fun z hz => (hD z (hDom hz)).1)
    (fun z hz => hI z (hDom (Ioo_subset_Icc_self hz)))
  have hp₀ : 0 < u t₀ := hU t₀ ht₀
  have hDen : 0 < 1+C*u t₀*(t-t₀) := by
    have h := sub_nonneg.mpr ht.1
    positivity
  have hOrd : 1+C*u t₀*(t-t₀) ≤ 1+C*u t₀*(b-t₀) :=
    add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2.le t₀)
      (mul_nonneg hC hp₀.le)) 1
  exact ⟨(hScreen t ⟨ht.1,le_rfl⟩).2,
    (div_le_div_of_nonneg_left hp₀.le hDen hOrd).trans hLo⟩

end EMClassification
#print axioms EMClassification.horizon_actual_infinite_partial_orbit_screen_height_buffer