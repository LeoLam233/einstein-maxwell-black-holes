import INPUT_FOUNDATION
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Set Filter
open scoped Topology Manifold
namespace EMClassification

theorem DerivativeFalloff.eventually_abs_le {R α : ℝ} {k : ℕ} {f : SpaceModel → ℝ}
    (hf : DerivativeFalloff R α k f) (ap : 0 < α) {δ : ℝ} (dp : 0 < δ) :
    ∃ B : ℝ, ∀ X : SpaceModel, B < ‖X‖ → |f X| ≤ δ := by
  obtain ⟨C,_,estimate⟩ := hf
  have ht : Tendsto (fun r : ℝ => C * r ^ (-α)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (show Tendsto (fun _ : ℝ => C) atTop (𝓝 C) from tendsto_const_nhds).mul
        (_root_.tendsto_rpow_neg_atTop ap)
  obtain ⟨D,small⟩ := eventually_atTop.1 (ht.eventually (isOpen_Iio.mem_nhds dp))
  refine ⟨max R D,?_⟩
  intro X hX
  have hR : R < ‖X‖ := (le_max_left R D).trans_lt hX
  have hD : D ≤ ‖X‖ := (le_max_right R D).trans hX.le
  have fee : |f X| ≤ C * ‖X‖ ^ (-α) := by
    simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,Nat.cast_zero,sub_zero] using
      estimate X hR 0 (Nat.zero_le k)
  exact fee.trans (small ‖X‖ hD).le

theorem AFFalloff.common_zeroth_radius {R α : ℝ} {h K : SpatialCov2}
    (af : AFFalloff R α h K) {δ : ℝ} (dp : 0 < δ) :
    ∃ D ≥ R, ∀ X : SpaceModel, D < ‖X‖ → ∀ i j,
      |h X i j - (if i=j then 1 else 0)| ≤ δ ∧ |K X i j| ≤ δ := by
  classical
  have ap : 0 < 1+α := add_pos zero_lt_one af.1
  choose B hB using fun i j => (af.2.1 i j).eventually_abs_le af.1 dp
  choose C hC using fun i j => (af.2.2 i j).eventually_abs_le ap dp
  let F : Ix3 × Ix3 → ℝ := fun y => max (B y.1 y.2) (C y.1 y.2)
  obtain ⟨S,hS⟩ := (Set.finite_range F).bddAbove
  refine ⟨max R S,le_max_left R S,?_⟩
  intro X hX i j
  have hrad : F (i,j) < ‖X‖ :=
    (hS ⟨(i,j),rfl⟩).trans_lt ((le_max_right R S).trans_lt hX)
  exact ⟨hB i j X ((le_max_left _ _).trans_lt hrad),
    hC i j X ((le_max_right _ _).trans_lt hrad)⟩

end EMClassification

#print axioms EMClassification.DerivativeFalloff.eventually_abs_le
#print axioms EMClassification.AFFalloff.common_zeroth_radius
