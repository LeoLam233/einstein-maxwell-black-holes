import TOD6_HORIZON_GENERATOR_NULL_TRANSVERSE_NONORTHOGONAL_R2

namespace EMClassification
noncomputable section

/-- The physical transverse null vector is unchanged by rewriting
the metric and all four source vectors in an actual chart. -/
theorem horizon_generator_null_nonorthogonal_covariant
    (B D : ChartBilinear) (L : SpaceTimeModel →L[ℝ] SpaceTimeModel)
    (k X Y t : SpaceTimeModel) (h : ∀ u v, D (L u) (L v) = B u v) :
    horizonGeneratorNullNonorthogonal D (L k) (L X) (L Y) (L t) =
      L (horizonGeneratorNullNonorthogonal B k X Y t) := by
  let W := (B k t)⁻¹ • t
  let Δ := horizonScreenGramDet B X Y
  let p := (B Y Y * B X W - B X Y * B Y W)/Δ
  let q := (B X X * B Y W - B X Y * B X W)/Δ
  let n := W-p • X-q • Y
  have hW : (D (L k) (L t))⁻¹ • L t = L W := by
    simp only [h,W,map_smul]
  have hΔ : horizonScreenGramDet D (L X) (L Y) = Δ := by
    simp only [horizonScreenGramDet,h,Δ]
  unfold horizonGeneratorNullNonorthogonal
  dsimp only
  rw [hW,hΔ]
  simp only [h]
  change horizonGeneratorNullTransverseCorrection D (L k)
    (L W-p • L X-q • L Y) = L (horizonGeneratorNullTransverseCorrection B k n)
  have hN : L W-p • L X-q • L Y = L n := by
    simp only [n,map_sub,map_smul]
  rw [hN]
  simp only [horizonGeneratorNullTransverseCorrection,h,map_sub,map_smul]

end
end EMClassification
#print axioms EMClassification.horizon_generator_null_nonorthogonal_covariant