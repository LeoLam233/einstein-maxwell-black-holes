import TOD6_HORIZON_MOSER_TEST_ADMISSIBILITY
import TOD6_HORIZON_MOSER_RADIAL_CUTOFF_FDERIV_R6
import Mathlib.Analysis.Calculus.MeanValue

open Set Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- A single true smooth radial cutoff supplies both the logarithmic
power test and the Sobolev target, with a uniform derivative price
and no separate admissibility hypotheses. -/
theorem horizon_moser_actual_radial_pair :
    ∃ K > 0, ∀ (W : SpaceModel → ℝ) {CW MW : NNReal}, LipschitzWith CW W →
      (∀ x, 1 ≤ W x) → (∀ x, |W x| ≤ MW) → ∀ (n : ℕ) {s t : ℝ},
      0 ≤ s → s < t →
      let η := horizonMoserRadialCutoff 0 s t
      let ψ := fun x => η x^2*W x^(2*n)
      let U := fun x => η x*W x^n
      (∀ x, 0 ≤ η x ∧ η x ≤ 1 ∧ ‖fderiv ℝ η x‖ ≤ 2*K/(t-s)) ∧
      (∀ x ∈ closedBall (0 : SpaceModel) s, η x = 1) ∧
      (∃ Cψ : NNReal, LipschitzWith Cψ ψ) ∧ (∀ x, 0 ≤ ψ x) ∧
      tsupport ψ ⊆ closedBall 0 t ∧
      (∃ CU : NNReal, LipschitzWith CU U) ∧ HasCompactSupport U ∧
      (∀ x, t < ‖x‖ → U x = 0) := by
  obtain ⟨K,hK,hQ⟩ := horizon_transition_deriv_bounded
  refine ⟨K,hK,?_⟩
  intro W CW MW hW hWone hWb n s t hs hst η ψ U
  obtain ⟨hη,hηK,hηS,hηb,hηOne⟩ := horizonMoserRadialCutoff_props (0:SpaceModel) hs hst
  let Cη : NNReal := ⟨2*K/(t-s),by positivity⟩
  have hD (x : SpaceModel) : ‖fderiv ℝ η x‖ ≤ 2*K/(t-s) :=
    horizon_moser_radial_cutoff_fderiv_bound 0 hs hst hK.le hQ x
  have hηLip : LipschitzWith Cη η := lipschitzWith_of_nnnorm_fderiv_le
    (hη.differentiable (by norm_num)) (fun x => hD x)
  have hηAbs (x : SpaceModel) : |η x| ≤ (1:NNReal) := by
    rw [abs_of_nonneg (hηb x).1]
    exact (hηb x).2
  have hW₀ (x : SpaceModel) : 0 ≤ W x := zero_le_one.trans (hWone x)
  obtain ⟨hψLip,hψ₀,hψS⟩ := horizon_moser_rough_power_test η W hηLip hW hηAbs hWb hW₀ (2*n)
  obtain ⟨C',hW'⟩ := horizon_bounded_lipschitz_nat_power W hW hWb n
  have hW'b (x : SpaceModel) : |W x^n| ≤ (MW^n:NNReal) := by
    rw [abs_pow,NNReal.coe_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hWb x) _
  have hULip := horizon_bounded_lipschitz_mul η (fun x => W x^n) hηLip hW' hηAbs hW'b
  have hUS : tsupport U ⊆ tsupport η := by
    apply closure_minimal _ isClosed_closure
    intro x hx
    apply subset_tsupport η
    intro h
    exact hx (by simp [U,h])
  refine ⟨fun x => ⟨(hηb x).1,(hηb x).2,hD x⟩,hηOne,hψLip,hψ₀,hψS.trans hηS,
    ⟨_,hULip⟩,hηK.of_isClosed_subset isClosed_closure hUS,?_⟩
  intro x hx
  by_contra h
  have hF := hηS (hUS (subset_tsupport U h))
  exact (not_le_of_gt hx) (by simpa only [mem_closedBall,dist_zero_right] using hF)

end
end EMClassification
#print axioms EMClassification.horizon_moser_actual_radial_pair