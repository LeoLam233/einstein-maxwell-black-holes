import TOD6_HORIZON_ACTUAL_CORNER_REAL_HESSIAN_PAYS_GRADIENT_ANGLE_R2
import TOD6_HORIZON_ACTUAL_CORNER_TRUE_ORIGINAL_PAIR_OPPOSITION
import TOD6_HORIZON_ACTUAL_CORNER_NORMALIZED_OPPOSITION_SCALAR
import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_UNIFORM_TWO_LABELS_R4

open Set Filter Function Metric
open scoped Topology ContDiff RealInnerProductSpace
namespace EMClassification
noncomputable section

/-- Local uniform sign dichotomy for the original pair of physical
height derivatives. The actual gap lower angle is produced from
the real Hessian bound, and all possible limits remain in the same
original local gap. -/
theorem horizon_corner_original_uniform_signed_labels_from_actual_hessian
    (p q : SpaceModel → ℝ) (R C : ℝ) (hR : 0 < R) (hC : 0 ≤ C)
    (M K L : NNReal) (hp : LipschitzWith K p) (hq : LipschitzWith L q)
    (h₀ : (p-q) 0 = 0)
    (hW : (0:SpaceModel) ∈ closure (ball 0 R ∩ {x | 0 < (p-q) x}))
    (hSmooth : ∀ y ∈ ball (0:SpaceModel) R, 0 < (p-q) y →
      ContDiffAt ℝ (1+1) p y ∧ ContDiffAt ℝ (1+1) q y)
    (hH : ∀ y ∈ ball (0:SpaceModel) R, 0 < (p-q) y →
      ‖fderiv ℝ (fderiv ℝ (p-q)) y‖ ≤ C*((p-q) y+‖fderiv ℝ (p-q) y‖))
    (hBound : ∀ y ∈ ball (0:SpaceModel) R, 0 < (p-q) y →
      ‖fderiv ℝ (fderiv ℝ p) y‖ ≤ M ∧ ‖fderiv ℝ (fderiv ℝ q) y‖ ≤ M) :
    ∃ r > (0:ℝ), r ≤ R ∧
      let W := ball (0:SpaceModel) r ∩ {x | 0 < (p-q) x}
      ∃ A ∈ horizonOriginalCornerGradientPairs W p q,
        ∃ e : SpaceModel, ‖e‖ = 1 ∧ 0 < (A.1-A.2) e ∧
          ∃ κ > (0:ℝ), ∀ᶠ x in 𝓝 (0:SpaceModel), x ∈ W →
            fderiv ℝ (p-q) x e ≤ -κ ∨ κ ≤ fderiv ℝ (p-q) x e := by
  have hC₀ : Continuous (p-q) := hp.continuous.sub hq.continuous
  have hS (y : SpaceModel) (hy : y ∈ ball (0:SpaceModel) R) (hpos : 0 < (p-q) y) :
      ContDiffAt ℝ (1+1) (p-q) y := (hSmooth y hy hpos).1.sub (hSmooth y hy hpos).2
  have hEq (y : SpaceModel) (hy : y ∈ ball (0:SpaceModel) R) (hpos : 0 < (p-q) y) :
      fderiv ℝ (p-q) y = fderiv ℝ p y-fderiv ℝ q y := by
    obtain ⟨h1,h2⟩ := hSmooth y hy hpos
    exact ((h1.differentiableAt (by decide)).hasFDerivAt.sub
      (h2.differentiableAt (by decide)).hasFDerivAt).fderiv
  obtain ⟨a,ha,hNear⟩ := horizon_corner_true_gap_nonzero_gradient_from_local_hessian (p-q) R C hR hC hC₀ h₀ hS hH
  obtain ⟨ε,hε,hLocal⟩ := Metric.mem_nhds_iff.mp hNear
  let r := min R ε
  have hr : 0 < r := lt_min hR hε
  have hRR : r ≤ R := min_le_left .. 
  let W := ball (0:SpaceModel) r ∩ {x | 0 < (p-q) x}
  have hW' : (0:SpaceModel) ∈ closure W := by
    rw [mem_closure_iff_nhds]
    intro U hU
    have hB : ball (0:SpaceModel) r ∈ 𝓝 0 := ball_mem_nhds _ hr
    obtain ⟨x,hxu,hxW⟩ := mem_closure_iff_nhds.mp hW _ (inter_mem hU hB)
    exact ⟨x,hxu.1,hxu.2,hxW.2⟩
  have hLower (y : SpaceModel) (hy : y ∈ ball (0:SpaceModel) r) (hpos : 0 < (p-q) y) :
      a ≤ ‖fderiv ℝ p y-fderiv ℝ q y‖ := by
    rw [←hEq y ((ball_subset_ball hRR) hy) hpos]
    exact hLocal (ball_subset_ball (min_le_right ..) hy) hpos
  obtain ⟨hTwo,hOpp⟩ := horizon_corner_true_original_limiting_pairs_and_opposition p q r C a hr hC ha M K L hp hq h₀ hW'
    (fun y hy => hSmooth y (ball_subset_ball hRR hy))
    (fun y hy => hH y (ball_subset_ball hRR hy)) (fun y hy => hBound y (ball_subset_ball hRR hy)) hLower
  obtain ⟨A,hA,hOther⟩ := hTwo
  have hNon (B : OriginalCornerGradientPair) (hB : B ∈ horizonOriginalCornerGradientPairs W p q) :
      B.1-B.2 ≠ 0 :=
    horizon_actual_corner_limit_gap_preserves_positive_lower W p q a ha
      (fun y hy => hLower y hy.1 hy.2) B hB
  have hAll (B : OriginalCornerGradientPair) (hB : B ∈ horizonOriginalCornerGradientPairs W p q) :
      B = A ∨ ∃ k > (0:ℝ), B.1-B.2 = -k • (A.1-A.2) := by
    rcases eq_or_ne B A with h|h
    · exact Or.inl h
    · exact Or.inr (horizon_corner_normalized_opposition_scalar _ _ (hNon A hA) (hNon B hB)
        (hOpp A hA B hB h.symm))
  have hFin : ∃ B : OriginalCornerGradientPair, ∀ Z ∈ horizonOriginalCornerGradientPairs W p q, Z = A ∨ Z = B := by
    rcases hOther with h|⟨B,_,_,h⟩
    · exact ⟨A,fun Z hZ => Or.inl (h Z hZ)⟩
    · exact ⟨B,h⟩
  obtain ⟨e,he,hAe,κ,hκ,hLabel⟩ := horizon_corner_original_gap_derivative_has_uniform_two_labels
    W p q K L hp hq A (hNon A hA) hAll hFin
  refine ⟨r,hr,hRR,A,hA,e,he,hAe,κ,hκ,?_⟩
  filter_upwards [hLabel] with x hx hX
  rw [hEq x (ball_subset_ball hRR hX.1) hX.2]
  exact hx hX

end
end EMClassification
#print axioms EMClassification.horizon_corner_original_uniform_signed_labels_from_actual_hessian
