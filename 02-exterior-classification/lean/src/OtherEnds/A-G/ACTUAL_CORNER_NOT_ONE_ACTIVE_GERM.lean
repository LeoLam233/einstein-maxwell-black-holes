import TOD6_OTHER_END_ACTUAL_ONE_ACTIVE_SIGNED_GERM_SAME_RAY
open Set Filter
open scoped Topology
namespace EMClassification
noncomputable section

/-- A genuinely two-active corner cannot overlap a single smooth active
boundary description at its center. The test vectors are actual
linearized directions in the same cut, not abstract branch labels. -/
theorem other_end_actual_corner_germ_not_same_as_one_active
    (f g a : SpaceModel → ℝ) (x u w p : SpaceModel)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (ha : DifferentiableAt ℝ a x)
    (hf0 : f x = 0) (hg0 : g x = 0) (ha0 : a x = 0)
    (hFu : fderiv ℝ f x u = 1) (hGu : fderiv ℝ g x u = 0)
    (hGw : fderiv ℝ g x w = 1) (hAp : fderiv ℝ a x p = 1) :
    ¬ (∀ᶠ y in 𝓝 x, 0 < a y ↔ (0 < f y ∧ 0 < g y)) := by
  intro hNear
  have h (z : SpaceModel) (hz : 0 < fderiv ℝ a x z) :
      0 ≤ fderiv ℝ f x z ∧ 0 ≤ fderiv ℝ g x z :=
    other_end_actual_same_two_signed_germs_weak_first_order_sector
      a a f g x z ha ha hf hg ha0 ha0 hf0 hg0
      (hNear.mono fun _ h' => ⟨fun hw' => h'.mp hw'.1,
        fun hw' => ⟨h'.mpr hw',h'.mpr hw'⟩⟩) hz hz
  obtain ⟨c,hc,hF⟩ := other_end_actual_one_active_positive_dual_is_same_ray
    (fderiv ℝ a x).toLinearMap (fderiv ℝ f x).toLinearMap p u hAp
    (by change fderiv ℝ f x u ≠ 0; rw [hFu]; exact one_ne_zero)
    (fun z hz => (h z hz).1)
  obtain ⟨d,hd,hG⟩ := other_end_actual_one_active_positive_dual_is_same_ray
    (fderiv ℝ a x).toLinearMap (fderiv ℝ g x).toLinearMap p w hAp
    (by change fderiv ℝ g x w ≠ 0; rw [hGw]; exact one_ne_zero)
    (fun z hz => (h z hz).2)
  have h1 : (1 : ℝ) = c * fderiv ℝ a x u := hFu.symm.trans (hF u)
  have h0 : (0 : ℝ) = d * fderiv ℝ a x u := hGu.symm.trans (hG u)
  have hz : fderiv ℝ a x u = 0 := (mul_eq_zero.mp h0.symm).resolve_left hd.ne'
  rw [hz,mul_zero] at h1
  exact one_ne_zero h1

end
end EMClassification
#print axioms EMClassification.other_end_actual_corner_germ_not_same_as_one_active
