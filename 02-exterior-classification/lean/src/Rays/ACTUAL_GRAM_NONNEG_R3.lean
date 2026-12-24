import RAY_ACTUAL_GRAM_AREA_MONOTONE
import GEODESIC_ACTUAL_WRITTEN_NEC

namespace EMClassification
noncomputable section

/-- The Gram determinant never becomes negative on the quotient screen.
The hypothesis represents the real Lorentz null orthogonal hyperplane. -/
theorem rayGramDet_of_nullPerp_nonneg (B : ChartBilinear) (k J K : SpaceTimeModel)
    (hpos : ∀ w, B k w = 0 → 0 ≤ B w w)
    (hs : B K J = B J K) (hJ : B k J = 0) (hK : B k K = 0) :
    0 ≤ rayGramDet (B J J) (B J K) (B K K) := by
  have ha := hpos J hJ
  have hd := hpos K hK
  have hquad (c : ℝ) : 0 ≤ B K K - 2*c*B J K + c^2 * B J J := by
    have hh : B k (K-c • J) = 0 := by
      simp only [map_sub,map_smul,hJ,hK,smul_zero,sub_zero]
    have h := hpos (K-c • J) hh
    simp only [map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,hs] at h
    convert h using 1; ring
  by_cases hz : B J J = 0
  · have hb : B J K = 0 := by
      by_contra hne
      have h := hquad ((B K K+1)/(2*B J K))
      rw [hz,mul_zero,add_zero] at h
      have hh : 2*((B K K+1)/(2*B J K))*B J K = B K K + 1 := by
        field_simp [hne]
      rw [hh] at h
      linarith only [h]
    simp only [rayGramDet,hz,hb,zero_mul,sub_zero,le_refl]
  · have h := hquad (B J K / B J J)
    have he : 0 ≤ B J J * (B K K - 2*(B J K / B J J)*B J K +
        (B J K / B J J)^2*B J J) := mul_nonneg ha h
    have hval : B J J * (B K K - 2*(B J K / B J J)*B J K +
        (B J K / B J J)^2 * B J J) = rayGramDet (B J J) (B J K) (B K K) := by
      unfold rayGramDet
      field_simp [hz]; ring
    exact hval ▸ he

end
end EMClassification

#print axioms EMClassification.rayGramDet_of_nullPerp_nonneg

