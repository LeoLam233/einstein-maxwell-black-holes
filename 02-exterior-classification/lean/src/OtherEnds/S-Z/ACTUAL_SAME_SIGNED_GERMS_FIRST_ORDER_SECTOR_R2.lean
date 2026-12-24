import TOD2_NORM_GAUSS_PULL_R5
import TOD6_HORIZON_GENERATOR_ACTUAL_OUTSIDE_DEFINING_AFFINE_GERM_R6

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For two actual signed descriptions of one original side, their
strict linearized inward sectors lie in one another's weak sectors.
Use the same real ray before taking its first derivative; do not
declare the smooth defining functions equal. -/
theorem other_end_actual_same_two_signed_germs_weak_first_order_sector
    (f g a b : E → ℝ) (x w : E)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (h0f : f x = 0) (h0g : g x = 0) (h0a : a x = 0) (h0b : b x = 0)
    (hSame : ∀ᶠ y in 𝓝 x, (0 < f y ∧ 0 < g y) ↔ (0 < a y ∧ 0 < b y))
    (hF : 0 < fderiv ℝ f x w) (hG : 0 < fderiv ℝ g x w) :
    0 ≤ fderiv ℝ a x w ∧ 0 ≤ fderiv ℝ b x w := by
  let r := normCutLine x w
  have h0 : r 0 = x := by simp [r,normCutLine]
  have hZ : normCutLine x w 0 = x := h0
  have hR : Tendsto r (𝓝[Ioi (0:ℝ)] 0) (𝓝 x) := by
    have hr : Tendsto r (𝓝 0) (𝓝 x) := by
      simpa only [hZ] using (normCutLine_jet x w).continuousAt.tendsto
    exact hr.mono_left nhdsWithin_le_nhds
  have hLE : 𝓝[Ioi (0:ℝ)] 0 ≤ 𝓝[≠] (0:ℝ) :=
    nhdsWithin_mono _ (fun t ht => (ne_of_gt ht : t ≠ 0))
  have hSlope (F : E → ℝ) (hD : DifferentiableAt ℝ F x) :
      Tendsto (slope (F ∘ r) 0) (𝓝[Ioi (0:ℝ)] 0) (𝓝 (fderiv ℝ F x w)) :=
    (hasDerivAt_iff_tendsto_slope.mp (norm_cut_line_derivative F (x:=x) (A:=w) hD)).mono_left hLE
  have hPositive (F : E → ℝ) (hD : DifferentiableAt ℝ F x) (h0F : F x = 0)
      (hPos : 0 < fderiv ℝ F x w) : ∀ᶠ t in 𝓝[Ioi (0:ℝ)] 0, 0 < F (r t) := by
    filter_upwards [(hSlope F hD).eventually (Ioi_mem_nhds hPos),self_mem_nhdsWithin] with t ht htp
    have htp' : 0 < t := htp
    change 0 < slope (F ∘ r) 0 t at ht
    rw [slope_def_module,sub_zero,Function.comp_apply,Function.comp_apply,h0,h0F,
      sub_zero,smul_eq_mul,←div_eq_inv_mul] at ht
    exact (div_pos_iff_of_pos_right htp').mp ht
  have hAB : ∀ᶠ t in 𝓝[Ioi (0:ℝ)] 0, 0 < a (r t) ∧ 0 < b (r t) := by
    filter_upwards [hPositive f hf h0f hF,hPositive g hg h0g hG,hR.eventually hSame] with t hp hq he
    exact he.mp ⟨hp,hq⟩
  have hWeak (F : E → ℝ) (hD : DifferentiableAt ℝ F x) (h0F : F x = 0)
      (hPos : ∀ᶠ t in 𝓝[Ioi (0:ℝ)] 0, 0 < F (r t)) : 0 ≤ fderiv ℝ F x w := by
    apply isClosed_Ici.mem_of_tendsto (hSlope F hD)
    filter_upwards [hPos,self_mem_nhdsWithin] with t hp ht
    change 0 ≤ slope (F ∘ r) 0 t
    have ht' : 0 < t := ht
    rw [slope_def_module,sub_zero,Function.comp_apply,Function.comp_apply,h0,h0F,
      sub_zero,smul_eq_mul,←div_eq_inv_mul]
    exact div_nonneg hp.le ht'.le
  exact ⟨hWeak a ha h0a (hAB.mono fun _ h => h.1),hWeak b hb h0b (hAB.mono fun _ h => h.2)⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_same_two_signed_germs_weak_first_order_sector