import TOD4_SCHAUDER_NEWTON_ACTUAL_CONVOLUTION_TAIL_R3
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! Direct limit of the true potential and gradient convolutions.
All inputs have one fixed support, and the domination uses a
locally integrable written kernel on one real receiver ball. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualNewton_fixed_compact_kernel_pointwise_limit
    (K : SpaceModel→ℝ) (k : LocallyIntegrable K volume)
    (f : ℕ→SpaceModel→ℝ) (g : SpaceModel→ℝ) (R B : ℝ) (R₀ : 0<R) (B₀ : 0≤B)
    (fc : ∀ n,Continuous (f n)) (fs : ∀ n,tsupport (f n)⊆closedBall (0:SpaceModel) R)
    (fb : ∀ n y,|f n y|≤B) (lim : ∀ y,Tendsto (fun n=>f n y) atTop (𝓝 (g y)))
    (x : SpaceModel) :
    Tendsto (fun n=>∫ y,K y*f n (x-y)) atTop (𝓝 (∫ y,K y*g (x-y))) := by
  let d := ‖x‖+R
  have d₀ : 0<d := add_pos_of_nonneg_of_pos (norm_nonneg _) R₀
  let φ : ContDiffBump (0:SpaceModel) := ⟨d,d+1,d₀,by linarith⟩
  let M := fun y=>B*‖K y*φ y‖
  have s (n : ℕ) : HasCompactSupport (f n) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure (fs n)
  have i (n : ℕ) : Integrable (fun y=>K y*f n (x-y)) volume := by
    let A := graphNewtonReflectAt x
    have hA := graphNewtonReflectAt_isometry x
    simpa only [smul_eq_mul,Function.comp_apply,A,graphNewtonReflectAt] using
      k.integrable_smul_right_of_hasCompactSupport ((fc n).comp hA.continuous)
        ((s n).comp_isClosedEmbedding hA.isClosedEmbedding)
  have mi : Integrable M volume := by
    have p : Integrable (fun y=>K y*φ y) volume := by
      simpa only [smul_eq_mul] using k.integrable_smul_right_of_hasCompactSupport (φ.contDiff (n:=0)).continuous φ.hasCompactSupport
    exact p.norm.const_mul B
  apply tendsto_integral_of_dominated_convergence M (fun n=>(i n).aestronglyMeasurable) mi
  · intro n
    filter_upwards [] with y
    by_cases h : f n (x-y)=0
    · rw [h,mul_zero,norm_zero]
      exact mul_nonneg B₀ (norm_nonneg _)
    · have q : x-y∈closedBall (0:SpaceModel) R := fs n (subset_closure h)
      have z : ‖x-y‖≤R := by simpa only [mem_closedBall,dist_zero_right] using q
      have Y : ‖y‖≤d := by
        calc
          _ = ‖x-(x-y)‖ := by congr 1; abel
          _ ≤ ‖x‖+‖x-y‖ := norm_sub_le _ _
          _ ≤ d := add_le_add_right z _
      have p : φ y=1 := φ.one_of_mem_closedBall (by simpa only [mem_closedBall,dist_zero_right] using Y)
      unfold M
      rw [p,mul_one,norm_mul,mul_comm B]
      exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using fb n (x-y)) (norm_nonneg _)
  · exact Eventually.of_forall (fun y=>(lim (x-y)).const_mul (K y))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNewton_fixed_compact_kernel_pointwise_limit
