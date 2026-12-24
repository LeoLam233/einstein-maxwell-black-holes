import TOD6_HORIZON_GENERATOR_PIECEWISE_RECIPROCAL_INTERIOR
import TOD6_HORIZON_GENERATOR_PIECEWISE_SCREEN_DISPLACEMENT
import TOD6_HORIZON_GENERATOR_FINITE_TUBE_SMALL_LAUNCH
import TOD6_HORIZON_GENERATOR_RECIPROCAL_FINITE_TIME_R2
import TOD6_HORIZON_GENERATOR_FINITE_SCREEN_DISPLACEMENT

open Set MeasureTheory
namespace EMClassification
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One uniform release height prevents either upper wall for *every*
actual lifted segment ending before the finite affine-time bound. -/
theorem horizon_generator_finite_parametric_tube_piecewise_half_widths_without_speed_integrability
    (C T M c rStar bStar : ℝ) (hC : 0 ≤ C) (hT : 0 < T) (hM : 0 ≤ M)
    (hc : 0 < c) (hr : 0 < rStar) (hb : 0 < bStar) :
    ∃ r₀ > 0, ∀ (K : Finset ℝ) (P u du : ℝ → ℝ) (B V : ℝ → E) (t : ℝ),
      0 ≤ t → t ≤ T → u 0 = r₀ → B 0 = 0 →
      (∀ s ∈ Icc 0 t, P s ≤ M) →
      ContinuousOn B (Icc 0 t) →
      (∀ s ∈ Ioo 0 t, s ∉ K → HasDerivAt B (V s) s) →
      (∀ s ∈ Icc 0 t, 0 < u s) →
      ContinuousOn u (Icc 0 t) →
      (∀ s ∈ Ioo 0 t, s ∉ K → HasDerivAt u (du s) s) →
      (∀ s ∈ Ioo 0 t, s ∉ K → du s ≤ C*(u s)^2-c*‖V s‖^2) →
      P t*u t < rStar/2 ∧ ‖B t‖ < bStar/2 := by
  obtain ⟨r₀,h₀,hSmall,hR,hB⟩ := horizon_generator_choose_finite_tube_release_height C T M c rStar bStar hr hb
  refine ⟨r₀,h₀,?_⟩
  intro K P u du B V t ht hle hu₀ hb₀ hP hBC hBV hU hUC hU' hI
  have hCap (s : ℝ) (hs : s ∈ Icc 0 t) : u s ≤ 2*u 0 := by
    have hst : Icc (0:ℝ) s ⊆ Icc 0 t := Icc_subset_Icc le_rfl hs.2
    apply horizon_generator_piecewise_finite_time_height_cap_interior K u du 0 s C hs.1
      (fun τ hτ => hU τ (hst hτ)) (hUC.mono hst) (fun τ hτ => hU' τ (Ioo_subset_Ioo le_rfl hs.2 hτ))
    · intro τ hτ hK
      exact (hI τ ((Ioo_subset_Ioo le_rfl hs.2) hτ) hK).trans
        (sub_le_self _ (mul_nonneg hc.le (sq_nonneg _)))
    · rw [sub_zero,hu₀]
      exact (mul_le_mul_of_nonneg_left (hs.2.trans hle) (mul_nonneg hC h₀.le)).trans hSmall.le
  have hRadius : P t*u t ≤ 2*M*r₀ := by
    have htt : t ∈ Icc 0 t := ⟨ht,le_rfl⟩
    calc
      P t*u t ≤ M*u t := mul_le_mul_of_nonneg_right (hP t htt) (hU t htt).le
      _ ≤ M*(2*u 0) := mul_le_mul_of_nonneg_left (hCap t htt) hM
      _ = 2*M*r₀ := by rw [hu₀]; ring
  refine ⟨hRadius.trans_lt hR,?_⟩
  rcases ht.lt_or_eq with htPos|htZero
  swap
  · rw [← htZero,hb₀,norm_zero]
    exact half_pos hb
  have hDisp := horizon_generator_actual_finite_screen_displacement_piecewise_without_speed_integrability
    K u du B V htPos hC hc hUC hBC hU' hBV (fun s hs => (hU s hs).le) hCap hI
  rw [hb₀,sub_zero,sub_zero,hu₀] at hDisp
  have hT' : t/c ≤ T/c := div_le_div_of_nonneg_right hle hc.le
  have hPos : 0 ≤ r₀+4*C*r₀^2*t := by positivity
  have hLin : r₀+4*C*r₀^2*t ≤ r₀+4*C*r₀^2*T :=
    add_le_add_right (mul_le_mul_of_nonneg_left hle (show 0 ≤ 4*C*r₀^2 by positivity)) r₀
  have hMon : (t/c)*(r₀+4*C*r₀^2*t) ≤ (T/c)*(r₀+4*C*r₀^2*T) :=
    mul_le_mul hT' hLin hPos (div_nonneg hT.le hc.le)
  have hSq := (hDisp.trans hMon).trans_lt hB
  by_contra! hv
  exact (not_lt_of_ge (pow_le_pow_left₀ (half_pos hb).le hv 2)) hSq

end
end EMClassification
#print axioms EMClassification.horizon_generator_finite_parametric_tube_piecewise_half_widths_without_speed_integrability