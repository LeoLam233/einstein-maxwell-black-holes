import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Normed.Operator.Basic
open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Work directly in the same Cartesian tail coordinates, rather than
choose a second chart splitting off the projection axis. -/
theorem other_end_compact_original_projection_equals_cartesian_frontier
    (K : Set X) (hK : IsCompact K) (P : X →L[ℝ] Y)
    (e : X) (he : P e = 0) (L : X →L[ℝ] ℝ) (heL : 0 < L e) :
    P '' K = P '' frontier K := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    let Q := K ∩ P ⁻¹' {P x}
    have hQ : IsCompact Q := hK.inter_right (isClosed_singleton.preimage P.continuous)
    have hNon : Q.Nonempty := ⟨x,hx,rfl⟩
    obtain ⟨w,hw,hMax⟩ := hQ.exists_isMaxOn hNon L.continuous.continuousOn
    have hW : P w = P x := hw.2
    have hwNot : w ∉ interior K := by
      intro hw'
      let c := fun s : ℝ => w+s • e
      have hc : Continuous c := by fun_prop
      have hc₀ : c 0 = w := by simp [c]
      have hNear : ∀ᶠ t in 𝓝 (0:ℝ), c t ∈ K := by
        apply hc.continuousAt.tendsto.eventually
        rw [hc₀]
        exact mem_interior_iff_mem_nhds.mp hw'
      obtain ⟨δ,hδ,hB⟩ := Metric.mem_nhds_iff.mp hNear
      let s := δ/2
      have hs : 0 < s := half_pos hδ
      have hs' : s ∈ ball (0:ℝ) δ := by
        rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos hs]
        exact half_lt_self hδ
      have hKs : c s ∈ K := hB hs'
      have hPs : P (c s) = P x := by simp [c,he,hW]
      have hh := hMax (show c s ∈ Q from ⟨hKs,hPs⟩)
      have hl : L (c s) = L w+s * L e := by simp [c]
      change L (c s) ≤ L w at hh
      rw [hl] at hh
      linarith [mul_pos hs heL]
    exact ⟨w,⟨subset_closure hw.1,hwNot⟩,hW⟩
  · exact image_mono (by rw [frontier,hK.isClosed.closure_eq]; exact sdiff_subset)

end
end EMClassification
#print axioms EMClassification.other_end_compact_original_projection_equals_cartesian_frontier




