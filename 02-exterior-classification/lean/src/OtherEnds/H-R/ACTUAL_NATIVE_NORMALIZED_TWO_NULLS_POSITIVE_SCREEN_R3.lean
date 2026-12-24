import TOD6_OTHER_END_ACTUAL_SCREEN_PRESERVING_SKEW_TWO_NULL_LINES_R3
import Mathlib.Tactic.Ring

namespace EMClassification
noncomputable section
variable {X V : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup V] [Module ℝ V]

/-- Positive orthogonal screen in the fixed physical cut split.
The two native directions are already normalized relative to one
unit normal, so this does not choose a new Lorentz frame. -/
theorem other_end_actual_normalized_native_null_pair_has_positive_common_screen
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (h : X →ₗ[ℝ] X →ₗ[ℝ] ℝ)
    (hs : ∀ u v, h u v = h v u) (hP : ∀ x ≠ 0, 0 < h x x)
    (n : V) (J : X →ₗ[ℝ] V) (hN : B n n = -1)
    (hL : ∀ w, B n (J w) = 0) (hR : ∀ w, B (J w) n = 0)
    (hJ : ∀ u v, B (J u) (J v) = h u v)
    (hSplit : ∀ z, ∃ (a : ℝ) (w : X), z = a • n + J w)
    (v w : X) (hv : h v v = 1) (hw : h w w = 1) (hne : v ≠ w) :
    B (n+J v) (n+J w) < 0 ∧
      ∀ z ≠ 0, B (n+J v) z = 0 → B (n+J w) z = 0 → 0 < B z z := by
  have Bsplit (a b : ℝ) (u t : X) :
      B (a • n+J u) (b • n+J t) = -a*b + h u t := by
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hN,hL,hR,hJ]
    ring
  have B₁ (u t : X) (b : ℝ) : B (n+J u) (b • n+J t) = -b+h u t := by
    simpa only [one_smul,neg_one_mul] using Bsplit 1 b u t
  constructor
  · have hD := hP (v-w) (sub_ne_zero.mpr hne)
    simp only [map_sub,LinearMap.sub_apply,hv,hw,hs w v] at hD
    simpa only [one_smul] using (show B (n+J v) ((1:ℝ) • n+J w) < 0 from by
      rw [B₁]; linarith only [hD])
  intro z hz hVz hWz
  obtain ⟨a,q,rfl⟩ := hSplit z
  rw [B₁] at hVz hWz
  rw [Bsplit]
  by_contra! hp
  have eq (u : X) (hu : h u u = 1) (huz : -a+h u q = 0) : q = a • u := by
    by_contra hne
    have hC := hP (q-a • u) (sub_ne_zero.mpr hne)
    simp only [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
      hs q u,hu] at hC
    rw [show h u q = a from by linarith only [huz]] at hC
    nlinarith only [hC,hp]
  have eq₁ := eq v hv hVz
  have eq₂ := eq w hw hWz
  by_cases ha : a = 0
  · exact hz (by simp [eq₁,ha])
  · have hEqual := congrArg (fun t : X => a⁻¹ • t) (eq₁.symm.trans eq₂)
    exact hne (by simpa only [inv_smul_smul₀ ha] using hEqual)

end
end EMClassification
#print axioms EMClassification.other_end_actual_normalized_native_null_pair_has_positive_common_screen