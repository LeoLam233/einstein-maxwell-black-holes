import MODEL_FOUNDATION_R3
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

theorem horizon_transition_deriv_bounded :
    ∃ K > 0, ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ K := by
  have hC : Continuous (fun t => |deriv Real.smoothTransition t|) :=
    ((Real.smoothTransition.contDiff (n:=1)).continuous_deriv le_rfl).abs
  obtain ⟨q,hq,hM⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hC.continuousOn
  let K := |deriv Real.smoothTransition q|+1
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K,hK,?_⟩
  intro t
  by_cases ht : t ∈ Icc (0:ℝ) 1
  · exact (hM ht).trans (by dsimp [K]; linarith)
  · have ho : t < 0 ∨ 1 < t := by
      by_contra! hn
      exact ht ⟨hn.1,hn.2⟩
    have hZ : deriv Real.smoothTransition t = 0 := by
      rcases ho with h0 | h1
      · have h : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0:ℝ) := by
          filter_upwards [Iio_mem_nhds h0] with s hs
          exact Real.smoothTransition.zero_of_nonpos hs.le
        exact ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq h).deriv
      · have h : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1:ℝ) := by
          filter_upwards [Ioi_mem_nhds h1] with s hs
          exact Real.smoothTransition.one_of_one_le hs.le
        exact ((hasDerivAt_const t (1:ℝ)).congr_of_eventuallyEq h).deriv
    simpa only [hZ,abs_zero] using hK.le

def horizonMoserRadialCutoff (x₀ : SpaceModel) (s t : ℝ) (x : SpaceModel) : ℝ :=
  1-Real.smoothTransition ((‖x-x₀‖^2-s^2)/(t^2-s^2))

theorem horizonMoserRadialCutoff_props (x₀ : SpaceModel) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    let η := horizonMoserRadialCutoff x₀ s t
    ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      tsupport η ⊆ closedBall x₀ t ∧ (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
      (∀ x ∈ closedBall x₀ s, η x = 1) := by
  dsimp only
  let η := horizonMoserRadialCutoff x₀ s t
  have ht : 0 < t := hs.trans_lt hst
  have hD : 0 < t^2-s^2 := sub_pos.mpr (pow_lt_pow_left₀ hst hs (by decide))
  have hC : ContDiff ℝ ∞ (fun x : SpaceModel => (‖x-x₀‖^2-s^2)/(t^2-s^2)) :=
    (((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const).div_const _
  have hη : ContDiff ℝ ∞ η :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp hC)
  have hOff (x : SpaceModel) (hx : t < ‖x-x₀‖) : η x = 0 := by
    have hq : 1 ≤ (‖x-x₀‖^2-s^2)/(t^2-s^2) :=
      (le_div_iff₀ hD).mpr (by
        have h := pow_lt_pow_left₀ hx ht.le (show (2:ℕ) ≠ 0 by decide)
        linarith)
    simp only [η,horizonMoserRadialCutoff,Real.smoothTransition.one_of_one_le hq,sub_self]
  have hS : tsupport η ⊆ closedBall x₀ t := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    by_contra hx'
    have h := lt_of_not_ge (show ¬dist x x₀ ≤ t from hx')
    exact hx (hOff x (by simpa only [dist_eq_norm] using h))
  refine ⟨hη,(isCompact_closedBall x₀ t).of_isClosed_subset isClosed_closure hS,hS,?_ ,?_⟩
  · intro x
    dsimp [η,horizonMoserRadialCutoff]
    exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
      sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  · intro x hx
    have hx' : ‖x-x₀‖ ≤ s := by simpa only [mem_closedBall,dist_eq_norm] using hx
    have hq : (‖x-x₀‖^2-s^2)/(t^2-s^2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) hx' _)) hD.le
    simp only [horizonMoserRadialCutoff,Real.smoothTransition.zero_of_nonpos hq,sub_zero]

end
end EMClassification
#print axioms EMClassification.horizon_transition_deriv_bounded
#print axioms EMClassification.horizonMoserRadialCutoff_props