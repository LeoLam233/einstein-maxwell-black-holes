import NULL_AREA_MOVING_PRIMITIVE_R3
import NULL_AREA_HORIZONTAL_FLUX
import Mathlib.Analysis.Calculus.MeanValue

open Set Filter Function MeasureTheory
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- The primitive of the actual horizontal flux has a uniform Lipschitz
bound on each compact rectangle in its scalar line and height variables. -/
theorem movingBoxPrimitive_lipschitzOn_rect {W : ℝ × ℝ → ℝ} (hW : ContDiff ℝ 1 W)
    (l a b m n : ℝ) :
    ∃ K : NNReal, LipschitzOnWith K (movingBoxPrimitive W l) (Icc a b ×ˢ Icc m n) := by
  let F : (ℝ × ℝ) × ℝ → ℝ := fun q => movingBoxIntegrand W l q.1 q.2
  have hF : ContDiff ℝ 1 F := by
    have hc : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ => q.1.2-l) :=
      contDiff_fst.snd.sub contDiff_const
    have ha : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ => (q.1.1,l+(q.1.2-l)*q.2)) :=
      contDiff_fst.fst.prodMk (contDiff_const.add (hc.mul contDiff_snd))
    exact hc.mul (hW.comp ha)
  let S := Icc a b ×ˢ Icc m n
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hcS : Convex ℝ S := (convex_Icc a b).prod (convex_Icc m n)
  have hcont : Continuous (fderiv ℝ F) := continuous_iff_continuousAt.mpr (fun z => by
    have hz : ContDiffAt ℝ (0+1) F z := hF.contDiffAt
    exact hz.fderiv_right_succ.continuousAt)
  have hDf : Continuous (fun z : (ℝ × ℝ) × ℝ =>
      (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ)) :=
    hcont.clm_comp continuous_const
  obtain ⟨M,hM⟩ := ((hS.prod (isCompact_Icc (a:=(0:ℝ)) (b:=1))).image hDf.norm).bddAbove
  let K : NNReal := Real.toNNReal M
  have hMK : M ≤ (K : ℝ) := le_max_left _ _
  have hd (x : ℝ × ℝ) : HasFDerivAt (movingBoxPrimitive W l)
      (∫ z in (0:ℝ)..1, intervalParamSlot F x z) x := by
    rw [show movingBoxPrimitive W l = (fun q => ∫ z in (0:ℝ)..1, F (q,z)) from
      funext (movingBoxPrimitive_unit W l)]
    exact intervalParam_deriv_jointC1 hF x 0 1
  refine ⟨K, hcS.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
    (fun x _ => (hd x).hasFDerivWithinAt) ?_⟩
  intro x hx
  change ‖∫ z in (0:ℝ)..1, intervalParamSlot F x z‖ ≤ (K : ℝ)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=(0:ℝ)) (b:=1) (C:=(K:ℝ)) (f:=intervalParamSlot F x) fun z hz =>
      (hM ⟨(x,z),⟨hx, by simpa only [uIcc_of_le zero_le_one] using uIoc_subset_uIcc hz⟩,rfl⟩).trans hMK
  simpa only [sub_zero,abs_one,mul_one,one_mul] using h

end
end EMClassification
#print axioms EMClassification.movingBoxPrimitive_lipschitzOn_rect
