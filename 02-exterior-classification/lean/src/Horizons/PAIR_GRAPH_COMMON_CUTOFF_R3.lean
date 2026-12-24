import TOD6_HORIZON_UPPER_SUPPORT_TEST_SUPPORT_R2
import TOD6_ACTUAL_HORIZON_AFFINE_TEST_LIFT_R2
import NULL_AREA_GRAPH_FLUX_LINEAR_READ_R2
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- One physical affine cutoff is identically one near both graph
traces over a common smaller base ball, and its four-dimensional
support stays inside the available affine chart. -/
theorem horizon_pair_graph_common_cutoff
    (b w : SpaceModel → ℝ) (hb : ContinuousAt b 0) (hw : ContinuousAt w 0)
    (hb₀ : b 0 = 0) (hw₀ : w 0 = 0) {R : ℝ} (hR : 0 < R) :
    let J := fluxBoxFrame 1 (by norm_num)
    ∃ χ : SpaceTimeModel → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ y, 0 ≤ χ y) ∧ tsupport χ ⊆ closedBall 0 R ∧
    ∃ r > 0, ∀ x ∈ ball 0 r,
      (∀ᶠ y in 𝓝 (J (b x,x)), χ y = 1) ∧
      (∀ᶠ y in 𝓝 (J (w x,x)), χ y = 1) := by
  dsimp only
  let J := fluxBoxFrame 1 (by norm_num)
  let B : ContDiffBump (0 : SpaceTimeModel) := ⟨R/2,R,by linarith,by linarith⟩
  have hNb : ∀ᶠ x : SpaceModel in 𝓝 0, J (b x,x) ∈ ball (0:SpaceTimeModel) (R/2) := by
    have hc : ContinuousAt (fun x : SpaceModel => J (b x,x)) 0 :=
      J.continuous.continuousAt.comp (hb.prodMk continuousAt_id)
    have hc₀ : J (b 0,0) = 0 := by rw [hb₀]; exact J.map_zero
    exact hc.tendsto.eventually (hc₀.symm ▸ Metric.ball_mem_nhds (0:SpaceTimeModel) (by linarith))
  have hNw : ∀ᶠ x : SpaceModel in 𝓝 0, J (w x,x) ∈ ball (0:SpaceTimeModel) (R/2) := by
    have hc : ContinuousAt (fun x : SpaceModel => J (w x,x)) 0 :=
      J.continuous.continuousAt.comp (hw.prodMk continuousAt_id)
    have hc₀ : J (w 0,0) = 0 := by rw [hw₀]; exact J.map_zero
    exact hc.tendsto.eventually (hc₀.symm ▸ Metric.ball_mem_nhds (0:SpaceTimeModel) (by linarith))
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp (hNb.and hNw)
  refine ⟨B,B.contDiff,B.hasCompactSupport,fun _ => B.nonneg,?_,r,hr,?_⟩
  · rw [B.tsupport_eq]
  · intro x hx
    obtain ⟨hxB,hxW⟩ := hB hx
    exact ⟨Filter.mem_of_superset (isOpen_ball.mem_nhds hxB) (fun y hy => B.one_of_mem_closedBall (ball_subset_closedBall hy)),
      Filter.mem_of_superset (isOpen_ball.mem_nhds hxW) (fun y hy => B.one_of_mem_closedBall (ball_subset_closedBall hy))⟩

/-- Build the original compact spacetime test from the cut-off and
the base test while retaining the horizontal support exactly. -/
theorem horizon_cut_base_test_props
    (χ : SpaceTimeModel → ℝ) (ψ : SpaceModel → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hψ : ContDiff ℝ ∞ ψ)
    (hχK : HasCompactSupport χ)
    (hχPos : ∀ y, 0 ≤ χ y) (hψPos : ∀ y, 0 ≤ ψ y) :
    let f := fun y => χ y * ψ (nullAreaGraphProjection y)
    ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ (∀ y, 0 ≤ f y) ∧
      tsupport f ⊆ tsupport χ ∧
      nullAreaGraphProjection '' tsupport f ⊆ tsupport ψ := by
  dsimp only
  let f := fun y => χ y*ψ (nullAreaGraphProjection y)
  have hS : tsupport f ⊆ tsupport χ :=
    closure_minimal (fun y hy => subset_tsupport χ (fun h => hy (by simp [f,h]))) isClosed_closure
  refine ⟨hχ.mul (hψ.comp nullAreaGraphProjection.contDiff),hχK.of_isClosed_subset isClosed_closure hS,
    fun y => mul_nonneg (hχPos y) (hψPos _),hS,?_⟩
  have hP : tsupport f ⊆ nullAreaGraphProjection ⁻¹' tsupport ψ := by
    apply closure_minimal _ (isClosed_closure.preimage nullAreaGraphProjection.continuous)
    intro y hy
    exact subset_tsupport ψ (fun h => hy (by simp [f,h]))
  rintro _ ⟨y,hy,rfl⟩
  exact hP hy

end
end EMClassification
#print axioms EMClassification.horizon_pair_graph_common_cutoff
#print axioms EMClassification.horizon_cut_base_test_props