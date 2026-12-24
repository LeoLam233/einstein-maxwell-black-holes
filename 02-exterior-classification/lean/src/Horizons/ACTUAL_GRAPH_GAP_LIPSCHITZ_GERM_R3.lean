import MODEL_FOUNDATION_R3
import TOD6_HORIZON_LOCAL_LIPSCHITZ_GAP_EXTENSION_R2
import Mathlib.Analysis.Calculus.ContDiff.RCLike

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- The extended rough unknown used for compact PDE tests agrees
with the original graph gap on a full physical neighborhood, not
just in trace or at the center. -/
theorem horizon_actual_graph_gap_lipschitz_germ
    (b w : SpaceModel → ℝ) {C : NNReal} (hb : LipschitzWith C b)
    (hw : ContDiffAt ℝ (1+1) w 0) (h₀ : w 0 = b 0)
    (hSide : ∀ᶠ x in 𝓝 0, b x ≤ w x) :
    ∃ r > 0, ∃ (v : SpaceModel → ℝ) (D : NNReal), LipschitzWith D v ∧
      (∀ x, v x ∈ Icc 0 1) ∧ v 0 = 0 ∧
      EqOn v (w-b) (closedBall 0 r) ∧
      ∀ x ∈ ball (0:SpaceModel) r, fderiv ℝ v x = fderiv ℝ (w-b) x := by
  obtain ⟨K,O,hO,hK⟩ := (hw.of_le (by norm_num : (1:WithTop ENat) ≤ 1+1)).exists_lipschitzOnWith
  have hD : ContinuousAt (w-b) 0 := hw.continuousAt.sub hb.continuous.continuousAt
  have hZ : (w-b) 0 = 0 := sub_eq_zero.mpr h₀
  have hUp : ∀ᶠ x in 𝓝 (0:SpaceModel), (w-b) x < 1 :=
    hD.tendsto.eventually (by rw [hZ]; exact Iio_mem_nhds zero_lt_one)
  have hOn : ∀ᶠ x in 𝓝 (0:SpaceModel), x ∈ O := hO
  obtain ⟨r,hr,hBox⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hOn.and (hSide.and hUp))
  have hLip : LipschitzOnWith (K+C) (w-b) (closedBall (0:SpaceModel) r) :=
    (hK.mono (fun x hx => (hBox hx).1)).sub hb.lipschitzOnWith
  have hBound : ∀ x ∈ closedBall (0:SpaceModel) r, (w-b) x ∈ Icc (0:ℝ) 1 :=
    fun x hx => ⟨sub_nonneg.mpr (hBox hx).2.1,(hBox hx).2.2.le⟩
  obtain ⟨v,hv,hEq,hV⟩ := horizon_bounded_real_lipschitz_extension hLip zero_le_one hBound
  refine ⟨r,hr,v,K+C,hv,hV,(hEq (mem_closedBall_self hr.le)).trans hZ,hEq,?_⟩
  intro x hx
  have he : v =ᶠ[𝓝 x] w-b :=
    (isOpen_ball.eventually_mem hx).mono (fun y hy => hEq (ball_subset_closedBall hy))
  exact he.fderiv_eq

end
end EMClassification
#print axioms EMClassification.horizon_actual_graph_gap_lipschitz_germ