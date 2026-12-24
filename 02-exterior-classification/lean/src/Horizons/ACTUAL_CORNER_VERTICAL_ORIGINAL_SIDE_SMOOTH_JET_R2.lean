import TOD6_HORIZON_ACTUAL_CORNER_VERTICAL_FULL_HESSIAN_BOUND_R2
import TOD6_HORIZON_ACTUAL_CORNER_ACTUAL_EPIGRAPH_LIP_SMOOTH_JET_R4

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- Smoothly extend the unmodified jet of one original physical height,
using its full Hessian identity and actual Lipschitz bound on the same
selected side, not a separately chosen smooth graph. -/
theorem original_corner_vertical_original_side_produces_smooth_jet
    (axis : SpaceModel) (a : SpaceModel → ℝ) (S : Set SpaceModel) (hS : Convex ℝ S)
    (top C ρ r : ℝ) (hC : 0 ≤ C) (hρ : 0 < ρ) (hr : 0 < r)
    (hBuffer : r+2*C*ρ < top) (h0 : (0:SpaceModel) ∈ S) (ha : a 0 = 0)
    (hLip : ∀ u ∈ S, ∀ v ∈ S, |a u-a v| ≤ C*‖u-v‖)
    (hLow : ∀ u ∈ S, -top ≤ a u)
    (b : SpaceModel → ℝ) (Kb K : NNReal) (hb : LipschitzWith Kb b) (hb₀ : b 0 = 0)
    (F : OriginalCornerFirstJet → OriginalCornerHessSlot) (hF : ContDiff ℝ ∞ F)
    (hActual : ∀ w ∈ originalWedgeEpigraph a S top,
      let z := originalCornerVerticalAffine axis w
      ContDiffAt ℝ (1+1) b z ∧ ‖fderiv ℝ (fderiv ℝ b) z‖ ≤ K ∧
        fderiv ℝ (fderiv ℝ b) z = F (z,b z,fderiv ℝ b z)) :
    let bV := b ∘ originalCornerVerticalAffine axis
    ∃ O : Set OriginalCornerVerticalDomain, IsOpen O ∧ 0 ∈ O ∧
      ∃ P : OriginalCornerVerticalDomain → OriginalCornerVerticalJet,
        ContDiffOn ℝ ∞ P O ∧ ∀ x ∈ O ∩ originalWedgeEpigraph a S top,
          P x = normOriginalWedgeFirstJet bV x := by
  dsimp only
  let A := originalCornerVerticalAffine axis
  let f := b ∘ A
  let Kf := Kb*‖A‖₊
  have hf : LipschitzWith Kf f := hb.comp A.lipschitzWith
  have hf₀ : f 0 = 0 := by simp only [f,Function.comp_apply,map_zero,hb₀]
  have hReg (w : OriginalCornerVerticalDomain) (hw : w ∈ originalWedgeEpigraph a S top) :
      ContDiffAt ℝ (1+1) f w := ((hActual w hw).1).comp w A.contDiff.contDiffAt
  have hDiff (w : OriginalCornerVerticalDomain) (hw : w ∈ originalWedgeEpigraph a S top) :
      DifferentiableAt ℝ f w ∧ DifferentiableAt ℝ (fderiv ℝ f) w :=
    ⟨(hReg w hw).differentiableAt (by decide),(hReg w hw).fderiv_right_succ.differentiableAt (by decide)⟩
  let KK := (K:ℝ)*‖A‖*‖A‖
  have hKK : 0 ≤ KK := by dsimp only [KK]; positivity
  have hBounds (w : OriginalCornerVerticalDomain) (hw : w ∈ originalWedgeEpigraph a S top) :
      ‖fderiv ℝ (fderiv ℝ f) w‖ ≤ KK :=
    original_corner_fixed_axis_full_Hessian_bound A b w (hActual w hw).1 K K.property (hActual w hw).2.1
  let E₀ := max ((Kf:ℝ)*max ρ top) (Kf:ℝ)
  have hEF (w : OriginalCornerVerticalDomain) (hw : w ∈ originalWedgeEpigraph a S top)
      (hW : ‖w.1‖ < ρ) (_ : w.2 < r) : ‖normOriginalWedgeFirstJet f w‖ ≤ E₀ := by
    have hWin : w.1 ∈ S ∧ a w.1 < w.2 ∧ w.2 < top := hw
    have hW₂ : |w.2| ≤ top := abs_le.mpr ⟨(hLow _ hWin.1).trans hWin.2.1.le,hWin.2.2.le⟩
    have hWNorm : ‖w‖ ≤ max ρ top := by
      rw [Prod.norm_def,Real.norm_eq_abs]
      exact max_le_max hW.le hW₂
    have hVal : ‖f w‖ ≤ (Kf:ℝ)*‖w‖ := by
      simpa only [hf₀,dist_zero_right] using hf.dist_le_mul w 0
    change max ‖f w‖ ‖fderiv ℝ f w‖ ≤ _
    exact max_le_max (hVal.trans (mul_le_mul_of_nonneg_left hWNorm Kf.property))
      (norm_fderiv_le_of_lipschitz ℝ hf)
  obtain ⟨Q,hQ,hLaw⟩ := original_corner_true_vertical_extension_rhs axis F hF
  have hSame (w : OriginalCornerVerticalDomain) (hw : w ∈ originalWedgeEpigraph a S top) :
      fderiv ℝ (fderiv ℝ f) w = Q (w,normOriginalWedgeFirstJet f w) :=
    hLaw b w (hActual w hw).1 (hActual w hw).2.2
  exact horizon_corner_actual_epigraph_lip_same_jet_smooth a S hS top C KK ρ r hC hKK hρ hr
    hBuffer h0 ha hLip f Kf hf hDiff hBounds E₀ hEF Q hQ hSame

end
end EMClassification
#print axioms EMClassification.original_corner_vertical_original_side_produces_smooth_jet
