import TOD6_OTHER_END_ACTUAL_ESCAPE_RADIAL_LIMIT_SUBSEQUENCE
import Mathlib.Analysis.Normed.Module.FiniteDimension
open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section

/-- Extract both actual far-corner normal directions along one and
the same retained subsequence. A physical gap bounded below in the
native Euclidean readout cannot disappear in the two limiting rays. -/
theorem other_end_actual_same_corner_normals_joint_limit_if_gap_nonzero
    (v w : ℕ → SpaceModel) (C d : ℝ)
    (hv : ∀ n, ‖v n‖ ≤ C) (hw : ∀ n, ‖w n‖ ≤ C)
    (hD : 0 < d) (hSep : ∀ n, d ≤ ‖v n-w n‖) :
    ∃ a b : SpaceModel, a ≠ b ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (v ∘ σ) atTop (𝓝 a) ∧ Tendsto (w ∘ σ) atTop (𝓝 b) ∧
      d ≤ ‖a-b‖ := by
  let K := closedBall (0:SpaceModel) C ×ˢ closedBall (0:SpaceModel) C
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  let q := fun n : ℕ => (v n,w n)
  have hq (n : ℕ) : q n ∈ K := ⟨by simpa only [mem_closedBall,dist_zero_right] using hv n,
    by simpa only [mem_closedBall,dist_zero_right] using hw n⟩
  obtain ⟨p,hp,σ,hσ,hLim⟩ := hK.isSeqCompact (x:=q) hq
  have h₁ : Tendsto (v ∘ σ) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hLim
  have h₂ : Tendsto (w ∘ σ) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hLim
  have hL : d ≤ ‖p.1-p.2‖ := ge_of_tendsto' (h₁.sub h₂).norm fun n => hSep (σ n)
  have hNe : p.1 ≠ p.2 := by
    intro he
    rw [he,sub_self,norm_zero] at hL
    exact (not_le_of_gt hD) hL
  exact ⟨p.1,p.2,hNe,σ,hσ,h₁,h₂,hL⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_same_corner_normals_joint_limit_if_gap_nonzero
