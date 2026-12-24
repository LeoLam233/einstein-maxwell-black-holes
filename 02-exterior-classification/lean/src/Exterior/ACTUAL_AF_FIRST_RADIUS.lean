import DOC_ACTUAL_AF_ZEROTH_RADIUS_R2
import Mathlib.Analysis.Calculus.FDeriv.Add

open Set Filter
open scoped Topology
namespace EMClassification

/-- A single one-over-radius modulus, usable for both the first metric
jet and the undifferentiated second fundamental form. -/
theorem DerivativeFalloff.scaled_slot {R α β : ℝ} {j k : ℕ} {f : SpaceModel → ℝ}
    (hf : DerivativeFalloff R β k f) (ap : 0 < α) (hj : j ≤ k)
    (he : -β - (j:ℝ) = -α - 1) {δ : ℝ} (dp : 0 < δ) :
    ∃ B : ℝ, ∀ X : SpaceModel, B < ‖X‖ → ‖iteratedFDeriv ℝ j f X‖ ≤ δ / ‖X‖ := by
  obtain ⟨C,_,estimate⟩ := hf
  have ht : Tendsto (fun r : ℝ => C * r ^ (-α)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (show Tendsto (fun _ : ℝ => C) atTop (𝓝 C) from tendsto_const_nhds).mul
        (_root_.tendsto_rpow_neg_atTop ap)
  obtain ⟨D,small⟩ := eventually_atTop.1 (ht.eventually (isOpen_Iio.mem_nhds dp))
  refine ⟨max R (max 0 D),?_⟩
  intro X hX
  have hR := (le_max_left _ _).trans_lt hX
  have hd := (le_max_right _ _).trans_lt hX
  have hpos := (le_max_left _ _).trans_lt hd
  have hle := (small ‖X‖ ((le_max_right _ _).trans hd.le)).le
  have h := estimate X hR j hj
  rw [he,Real.rpow_sub hpos,Real.rpow_one,← mul_div_assoc] at h
  exact h.trans (div_le_div_of_nonneg_right hle hpos.le)

theorem AFFalloff.common_first_radius {R α : ℝ} {h K : SpatialCov2}
    (af : AFFalloff R α h K) {δ : ℝ} (dp : 0 < δ) :
    ∃ D ≥ R, ∀ X : SpaceModel, D < ‖X‖ → ∀ i j,
      ‖fderiv ℝ (fun Y => h Y i j) X‖ ≤ δ / ‖X‖ ∧ |K X i j| ≤ δ / ‖X‖ := by
  classical
  choose B hB using fun i j => (af.2.1 i j).scaled_slot af.1
    (by decide : 1 ≤ 2) (by norm_num) dp
  choose C hC using fun i j => (af.2.2 i j).scaled_slot af.1
    (by decide : 0 ≤ 1) (by simp;ring) dp
  let F : Ix3 × Ix3 → ℝ := fun y => max (B y.1 y.2) (C y.1 y.2)
  obtain ⟨S,hS⟩ := (Set.finite_range F).bddAbove
  refine ⟨max R S,le_max_left R S,?_⟩
  intro X hX i j
  have hrad : F (i,j) < ‖X‖ :=
    (hS ⟨(i,j),rfl⟩).trans_lt ((le_max_right R S).trans_lt hX)
  have hm := hB i j X ((le_max_left _ _).trans_lt hrad)
  have hk := hC i j X ((le_max_right _ _).trans_lt hrad)
  rw [norm_iteratedFDeriv_one,fderiv_sub_const] at hm
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at hk
  exact ⟨hm,hk⟩

end EMClassification
#print axioms EMClassification.DerivativeFalloff.scaled_slot
#print axioms EMClassification.AFFalloff.common_first_radius
