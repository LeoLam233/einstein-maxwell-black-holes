import TOD4_AF_POTENTIAL_SPHERE_R5
import TOD4_RADIAL_POTENTIAL_LIMIT_CORE

/-! Assemble radial integration and real angular comparisons. The
limit and decay are uniform in the direction in the same original end. -/
namespace EMClassification.Tod4
open Filter Set Function MeasureTheory
open scoped Topology ContDiff
noncomputable section

theorem originalFarPotential_radial_limit
    (u : SpaceModel → ℝ) (Du : SpaceModel → SpaceModel →L[ℝ] ℝ)
    (R δ C : ℝ) (hR : 0 < R) (hδ : 0 < δ) (hC : 0 ≤ C)
    (hDu : ContinuousOn Du {x : SpaceModel | R < ‖x‖})
    (hd : ∀ x : SpaceModel, R < ‖x‖ → HasFDerivAt u (Du x) x)
    (hPrice : ∀ x : SpaceModel, R < ‖x‖ → ‖Du x‖ ≤ C*‖x‖^(-1-δ : ℝ))
    (e : SpaceModel) (he : ‖e‖ = 1) :
    ∃ l : ℝ, Tendsto (fun r : ℝ => u (r • e)) atTop (𝓝 l) ∧
      ∀ r : ℝ, R+1 ≤ r → ‖u (r • e)-l‖ ≤ (C/δ)*r^(-δ : ℝ) := by
  let L : ℝ → ℝ := fun r => u (r • e)
  let dL : ℝ → ℝ := fun r => Du (r • e) e
  have hdL (r : ℝ) (hr : R+1 ≤ r) : HasDerivAt L (dL r) r := by
    have hp : 0 < r := by linarith only [hR,hr]
    have hfar : R < ‖r • e‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp,he,mul_one]
      linarith only [hr]
    have hs : HasDerivAt (fun t : ℝ => t • e) e r := by
      simpa only [one_smul] using (hasDerivAt_id' r).smul_const e
    exact (hd (r • e) hfar).comp_hasDerivAt r hs
  have hp (r : ℝ) (hr : R+1 ≤ r) : ‖dL r‖ ≤ C*r^(-1-δ : ℝ) := by
    have hr0 : 0 < r := by linarith only [hR,hr]
    have hnorm : ‖r • e‖ = r := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr0,he,mul_one]
    have hfar : R < ‖r • e‖ := by rw [hnorm]; linarith only [hr]
    change ‖Du (r • e) e‖ ≤ _
    calc
      _ ≤ ‖Du (r • e)‖ * ‖e‖ := (Du (r • e)).le_opNorm _
      _ ≤ _ := by
        have h := hPrice (r • e) hfar
        rw [hnorm] at h
        simpa only [he,mul_one] using h
  have hV (r s : ℝ) (hr : R+1 ≤ r) (hs : r ≤ s) : ‖L r-L s‖ ≤ (C/δ)*r^(-δ : ℝ) := by
    have hr0 : 0 < r := by linarith only [hR,hr]
    have hm : MapsTo (fun t : ℝ => t • e) (Icc r s) {x : SpaceModel | R < ‖x‖} := by
      intro t ht
      have ht0 : 0 < t := hr0.trans_le ht.1
      change R < ‖t • e‖
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht0,he,mul_one]
      linarith only [hr,ht.1]
    have hc : ContinuousOn dL (Icc r s) :=
      (hDu.comp (continuous_id.smul continuous_const).continuousOn hm).clm_apply continuousOn_const
    have h := original_killing_radial_skew_variation L dL δ r s C 1 hδ hr0 hC
      (by norm_num) (fun t ht => (hdL t (hr.trans ht.1)).continuousAt.continuousWithinAt)
      hc (fun t ht => hdL t (hr.trans ht.1.le))
      (fun t ht => by simpa only [mul_one] using hp t (hr.trans ht.1))
      r ⟨le_rfl,hs⟩ s ⟨hs,le_rfl⟩
    exact h.trans_eq (by ring)
  exact radial_power_limit_of_finite_variation L (R+1) δ (C/δ) hδ hV

theorem originalFarPotential_uniform_limit
    (u : SpaceModel → ℝ) (Du : SpaceModel → SpaceModel →L[ℝ] ℝ)
    (R δ C : ℝ) (hR : 0 < R) (hδ : 0 < δ) (hC : 0 ≤ C)
    (hDu : ContinuousOn Du {x : SpaceModel | R < ‖x‖})
    (hd : ∀ x : SpaceModel, R < ‖x‖ → HasFDerivAt u (Du x) x)
    (hPrice : ∀ x : SpaceModel, R < ‖x‖ → ‖Du x‖ ≤ C*‖x‖^(-1-δ : ℝ))
    (e v : SpaceModel) (he : ‖e‖ = 1) (hv : ‖v‖ = 1) (hev : inner ℝ e v = 0) :
    ∃ l : ℝ, Tendsto (fun r : ℝ => u (r • e)) atTop (𝓝 l) ∧
      ∀ x : SpaceModel, (max (2*R) (R+1)) < ‖x‖ →
        ‖u x-l‖ ≤ (C/δ + 6*C/(2:ℝ)^(-1-δ : ℝ))*‖x‖^(-δ : ℝ) := by
  obtain ⟨l,hl,hL⟩ := originalFarPotential_radial_limit u Du R δ C hR hδ hC hDu hd hPrice e he
  refine ⟨l,hl,?_⟩
  intro x hx
  let r := ‖x‖
  have hr : 2*R < r := (le_max_left _ _).trans_lt hx
  have hr' : R+1 ≤ r := (le_max_right _ _).trans hx.le
  have hr0 : 0 < r := by linarith only [hR,hr]
  let a : SpaceModel := r⁻¹ • x
  have ha : ‖a‖ = 1 := by
    change ‖r⁻¹ • x‖ = 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr0)]
    exact inv_mul_cancel₀ hr0.ne'
  have hax : r • a = x := by
    unfold a
    rw [smul_smul,mul_inv_cancel₀ hr0.ne',one_smul]
  have hA := farPotential_fixed_axis_angular_estimate u Du R δ C r hR.le hδ hC hr
    hDu hd hPrice a e v ha he hv hev
  rw [hax] at hA
  have hRem : 6*C*r*(r/2)^(-1-δ : ℝ) = (6*C/(2:ℝ)^(-1-δ : ℝ))*r^(-δ : ℝ) := by
    have hPow : r * r^(-1-δ : ℝ) = r^(-δ : ℝ) := by
      conv_lhs => enter [1]; rw [← Real.rpow_one r]
      rw [← Real.rpow_add hr0]
      congr 1
      ring
    rw [Real.div_rpow hr0.le (by norm_num)]
    calc
      _ = (6*C/(2:ℝ)^(-1-δ : ℝ))*(r*r^(-1-δ : ℝ)) := by ring
      _ = _ := by rw [hPow]
  rw [hRem] at hA
  calc
    _ = ‖(u x-u (r • e))+(u (r • e)-l)‖ := by congr 1; ring
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := by
      have hs := add_le_add hA (hL r hr')
      change _ ≤ (C/δ + 6*C/(2:ℝ)^(-1-δ : ℝ))*r^(-δ : ℝ)
      exact hs.trans_eq (by ring)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.originalFarPotential_radial_limit
#print axioms EMClassification.Tod4.originalFarPotential_uniform_limit