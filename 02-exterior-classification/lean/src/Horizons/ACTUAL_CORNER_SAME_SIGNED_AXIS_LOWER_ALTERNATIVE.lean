import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_BOTTOM_DISKS_FROM_OPPOSITE_LIMIT
import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_GRADIENT_PAIR_CLUSTER_R3

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification

/-- The existing signed axis has either no negative sheet arbitrarily
near its actual corner, or the same physical negative-gradient label
fills common bottom disks in that axis. -/
theorem original_corner_same_signed_axis_no_lower_or_common_bottom
    (p q : SpaceModel → ℝ) (K L : NNReal) (hp : LipschitzWith K p) (hq : LipschitzWith L q)
    (h0 : (p-q) 0 = 0) (e : SpaceModel) (he : ‖e‖ = 1)
    (r C κ : ℝ) (hr : 0 < r) (hC : 0 ≤ C) (hκ : 0 < κ)
    (hDiff : ∀ x ∈ ball (0:SpaceModel) r, 0 < (p-q) x →
      ContDiffAt ℝ (1+1) p x ∧ ContDiffAt ℝ (1+1) q x)
    (hH : ∀ x ∈ ball (0:SpaceModel) r, 0 < (p-q) x →
      ‖fderiv ℝ (fderiv ℝ (p-q)) x‖ ≤ C*((p-q) x+‖fderiv ℝ (p-q) x‖))
    (hSigned : ∀ x ∈ ball (0:SpaceModel) r, 0 < (p-q) x →
      fderiv ℝ (p-q) x e ≤ -κ ∨ κ ≤ fderiv ℝ (p-q) x e) :
    (∀ᶠ x in 𝓝 (0:SpaceModel), x ∈ ball 0 r → 0 < (p-q) x → κ ≤ fderiv ℝ (p-q) x e) ∨
    (∃ ε > (0:ℝ), ∃ η > (0:ℝ), ∀ a ∈ Ioo 0 ε, ∀ y : SpaceModel, ‖y‖ ≤ η*a →
      0 < (p-q) ((-a) • e+y) ∧ fderiv ℝ (p-q) ((-a) • e+y) e ≤ -κ) := by
  classical
  let W : Set SpaceModel := {x | x ∈ ball 0 r ∧ 0 < (p-q) x ∧ fderiv ℝ (p-q) x e ≤ -κ}
  by_cases hCl : (0:SpaceModel) ∈ closure W
  · right
    obtain ⟨B,s,hs,hs0,hB⟩ := horizon_actual_corner_original_gradient_limit_pairs_nonempty W p q hCl K L hp hq
    let Q := B.1-B.2
    have hD (x : SpaceModel) (hx : x ∈ ball (0:SpaceModel) r) (hpos : 0 < (p-q) x) :
        ContDiffAt ℝ (1+1) (p-q) x := (hDiff x hx hpos).1.sub (hDiff x hx hpos).2
    have hEq (j : ℕ) : fderiv ℝ (p-q) (s j) = fderiv ℝ p (s j)-fderiv ℝ q (s j) := by
      obtain ⟨h1,h2⟩ := hDiff (s j) (hs j).1 (hs j).2.1
      exact ((h1.differentiableAt (by decide)).hasFDerivAt.sub
        (h2.differentiableAt (by decide)).hasFDerivAt).fderiv
    have hbP : Tendsto (fun j => fderiv ℝ p (s j)) atTop (𝓝 B.1) :=
      continuous_fst.continuousAt.tendsto.comp hB
    have hbQ : Tendsto (fun j => fderiv ℝ q (s j)) atTop (𝓝 B.2) :=
      continuous_snd.continuousAt.tendsto.comp hB
    have hL : Tendsto (fun j => fderiv ℝ (p-q) (s j)) atTop (𝓝 Q) :=
      (hbP.sub hbQ).congr (fun j => (hEq j).symm)
    have hQ : Q e ≤ -κ := by
      have ht : Tendsto (fun j => fderiv ℝ (p-q) (s j) e) atTop (𝓝 (Q e)) :=
        (ContinuousLinearMap.apply ℝ ℝ e).continuous.continuousAt.tendsto.comp hL
      exact isClosed_Iic.mem_of_tendsto ht (Eventually.of_forall (fun j => (hs j).2.2))
    exact horizon_corner_original_bottom_disks_from_opposite_limit (p-q)
      (hp.continuous.sub hq.continuous) h0 s hs0 (fun j => (hs j).2.1) Q hL e he
      (hQ.trans_lt (neg_lt_zero.mpr hκ)) r C κ hr hC hκ hD hH hSigned
  · left
    have hn : ∀ᶠ x in 𝓝 (0:SpaceModel), x ∉ W := (show ∀ᶠ x in 𝓝 (0:SpaceModel), x ∈ (closure W)ᶜ from
      isClosed_closure.isOpen_compl.mem_nhds hCl).mono
      (fun _ hx => fun hxW => hx (subset_closure hxW))
    filter_upwards [hn] with x hx hb hp
    rcases hSigned x hb hp with h|h
    · exact (hx ⟨hb,hp,h⟩).elim
    · exact h

end EMClassification
#print axioms EMClassification.original_corner_same_signed_axis_no_lower_or_common_bottom
