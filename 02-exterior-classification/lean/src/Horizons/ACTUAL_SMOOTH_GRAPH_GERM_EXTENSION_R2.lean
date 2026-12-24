import TOD6_HORIZON_PAIR_GRAPH_COMMON_CUTOFF_R3
import NULL_AREA_ZERO_EXTEND_FIELD

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

theorem horizon_actual_smooth_graph_germ_extension
    (b : SpaceModel → ℝ) {O : Set SpaceModel} (hO : IsOpen O) (h₀ : 0 ∈ O)
    (hb : ContDiffOn ℝ ∞ b O) :
    ∃ r > 0, ∃ b' : SpaceModel → ℝ, ContDiff ℝ ∞ b' ∧
      EqOn b' b (closedBall 0 r) ∧
      ∀ x ∈ ball (0:SpaceModel) r, fderiv ℝ b' x = fderiv ℝ b x := by
  obtain ⟨R,hR,hSub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hO.mem_nhds h₀)
  let χ : ContDiffBump (0 : SpaceModel) := ⟨R/2,R,by positivity,by linarith⟩
  let b' := fun x => χ x*b x
  have hχ : tsupport (χ : SpaceModel → ℝ) = closedBall 0 R := χ.tsupport_eq
  have hS : support b' ⊆ closedBall (0:SpaceModel) R := by
    intro x hx
    rw [← hχ]
    exact subset_tsupport χ (fun h => hx (by simp [b',h]))
  have hSmooth : ContDiff ℝ ∞ b' :=
    nullArea_contDiff_of_support_inside isClosed_closedBall hSub hS
      (fun x hx => χ.contDiff.contDiffAt.mul ((hb x hx).contDiffAt (hO.mem_nhds hx)))
  have hEq : EqOn b' b (closedBall 0 (R/2)) := by
    intro x hx
    change χ x*b x = b x
    rw [χ.one_of_mem_closedBall hx,one_mul]
  refine ⟨R/2,half_pos hR,b',hSmooth,hEq,?_⟩
  intro x hx
  have he : b' =ᶠ[𝓝 x] b := (isOpen_ball.eventually_mem hx).mono (fun y hy => hEq (ball_subset_closedBall hy))
  exact he.fderiv_eq

end
end EMClassification
#print axioms EMClassification.horizon_actual_smooth_graph_germ_extension
