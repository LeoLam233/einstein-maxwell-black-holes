import TOD6_HORIZON_ACTUAL_CORNER_WRITTEN_EPIGRAPH_EDGE_LIPSCHITZ_R3
import TOD6_HORIZON_ACTUAL_CORNER_ACTUAL_EDGE_ZERO_AND_SIGNED_ORDER_R3

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- From one real signed cone and the original common local height
bounds, construct the actual Lipschitz top-side lip on a genuine
transverse disk through the original corner point. -/
theorem horizon_corner_original_one_side_exact_Lipschitz_lip_with_room
    (d : SpaceModel → ℝ) (K : NNReal) (hLip : LipschitzWith K d) (h₀ : d 0 = 0)
    (axis : SpaceModel) (hN : ‖axis‖ = 1) (κ r ε η : ℝ)
    (hκ : 0 < κ) (hr : 0 < r) (hε : 0 < ε) (hη : 0 < η)
    (hSigned : ∀ x ∈ ball (0:SpaceModel) r, 0 < d x →
      ContDiffAt ℝ (1+1) d x ∧
        (fderiv ℝ d x axis ≤ -κ ∨ κ ≤ fderiv ℝ d x axis))
    (hTop : ∀ a ∈ Ioo 0 ε, ∀ y : SpaceModel, ‖y‖ ≤ η*a →
      0 < d (a • axis+y) ∧ κ ≤ fderiv ℝ d (a • axis+y) axis) :
    ∃ v > (0:ℝ), ∃ b > (0:ℝ), ∃ A : SpaceModel → ℝ,
      A 0 = 0 ∧
      (∀ y ∈ closedBall (0:SpaceModel) v, A y ∈ Ioo (-b) b ∧ d (A y • axis+y) = 0 ∧
        ∀ t ∈ Ioo (-b) b, (0 < d (t • axis+y) ∧ 0 < fderiv ℝ d (t • axis+y) axis) ↔ A y < t) ∧
      (∀ y ∈ closedBall (0:SpaceModel) v, ∀ t ∈ Ioo (-b) b, t • axis+y ∈ ball (0:SpaceModel) r) ∧
      ∀ y ∈ closedBall (0:SpaceModel) v, ∀ z ∈ closedBall (0:SpaceModel) v,
        |A y-A z| ≤ ((K:ℝ)/κ)*‖y-z‖ := by
  let a := min (ε/4) (r/8)
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have haR : a ≤ r/8 := min_le_right ..
  have haε : a ≤ ε/4 := min_le_left ..
  have hAε : a ∈ Ioo 0 ε := ⟨ha,by linarith only [haε,hε]⟩
  let b := 2*a
  have hb : 0 < b := by dsimp only [b]; positivity
  let η₀ := min a (η*a)
  have hη₀ : 0 < η₀ := lt_min ha (mul_pos hη ha)
  have hSmallLip (y : SpaceModel) (_ : ‖y‖ ≤ η₀) : |d y-d 0| ≤ (K:ℝ)*‖y‖ := by
    have h := hLip.dist_le_mul y 0
    simpa only [Real.dist_eq,dist_zero_right] using h
  obtain ⟨v,hv,hvη,hSmall⟩ := horizon_corner_uniform_original_lower_buffer d κ a η₀ (K:ℝ) hκ ha hη₀
    K.property h₀ hSmallLip
  let S := closedBall (0:SpaceModel) v
  have hvNorm (y : SpaceModel) (hy : y ∈ S) : ‖y‖ ≤ v := by
    change dist y 0 ≤ v at hy
    simpa only [dist_zero_right] using hy
  have hRoom (y : SpaceModel) (hy : y ∈ S) (t : ℝ) (ht : t ∈ Ioo (-b) b) :
      t • axis+y ∈ ball (0:SpaceModel) r := by
    apply mem_ball_zero_iff.mpr
    have htt : |t| < b := abs_lt.mpr ht
    have hNorm := norm_add_le (t • axis) y
    rw [norm_smul,Real.norm_eq_abs,hN,mul_one] at hNorm
    have hvA : ‖y‖ ≤ a := (hvNorm y hy).trans (hvη.trans (min_le_left ..))
    dsimp only [b] at htt
    linarith only [hNorm,hvA,htt,haR,hr]
  have hSign' (y : SpaceModel) (hy : y ∈ S) (t : ℝ) (ht : t ∈ Ioo (-b) b) (hpos : 0 < d (t • axis+y)) :=
    hSigned (t • axis+y) (hRoom y hy t ht) hpos
  have hTa : a ∈ Ioo (-b) b := by dsimp only [b]; exact ⟨by linarith only [ha],by linarith only [ha]⟩
  have hTop' (y : SpaceModel) (hy : y ∈ S) : 0 < d (a • axis+y) ∧ 0 < fderiv ℝ d (a • axis+y) axis := by
    obtain ⟨hP,hD⟩ := hTop a hAε y ((hvNorm y hy).trans (hvη.trans (min_le_right ..)))
    exact ⟨hP,hκ.trans_le hD⟩
  have hLo : -b < -a := by dsimp only [b]; linarith only [ha]
  obtain ⟨A,hA⟩ := horizon_corner_true_written_vertical_family_exact_epigraph d hLip.continuous axis S
    (-b) b κ (-a) a hLo (neg_lt_zero.mpr ha) hb hκ hTa hTop' hSign'
    (fun y hy => by rw [neg_neg]; exact hSmall y (hvNorm y hy))
  have hCenter := hA 0 (mem_closedBall_self hv.le)
  have hA₀ : A 0 = 0 := by
    refine horizon_corner_actual_epigraph_edge_center_zero (fun t => d (t • axis))
      (fun t => fderiv ℝ d (t • axis) axis) (A 0) (-b) b hCenter.1 (neg_lt_zero.mpr hb) hb
      (by simpa only [zero_smul] using h₀) ?_ ?_
    · intro t ht
      simpa only [add_zero] using hCenter.2.2 t ht
    · refine ⟨ε,hε,?_⟩
      intro t ht
      obtain ⟨hP,hD⟩ := hTop t ht 0 (by rw [norm_zero]; exact mul_nonneg hη.le ht.1.le)
      simpa only [add_zero] using And.intro hP (hκ.trans_le hD)
  exact ⟨v,hv,b,hb,A,hA₀,hA,hRoom,
    horizon_corner_true_written_epigraph_edge_is_Lipschitz d hLip.continuous axis S A (-b) b κ K hκ hLip hA hSign'⟩

end
end EMClassification
#print axioms EMClassification.horizon_corner_original_one_side_exact_Lipschitz_lip_with_room
