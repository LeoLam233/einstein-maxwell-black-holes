import NULL_AREA_FLUX_GRAM_VOLUME_R4
import NULL_AREA_PROJECTED_DET_R3
import RAY_ACTUAL_NORMALIZED_AREA_R2

open Set
namespace EMClassification
noncomputable section

theorem normalizedRayArea_mul_start {D : ℝ → ℝ} (h₀ : 0 < D 0) (s : ℝ) :
    normalizedRayArea D s * Real.sqrt (D 0) = Real.sqrt (D s) := by
  unfold normalizedRayArea
  exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr h₀).ne'

/-- Pointwise signed flux identity before any integration. The true
volume times the projected ray Jacobian supplies a factor b, and the
normalized graph covector divides by that very same b. The remaining
factor is area relative to the original sphere's density. -/
theorem nullFlux_cancel_vertical
    (g W : Matrix (Fin 4) (Fin 4) ℝ) (a b c d j h l : ℝ)
    (hW : W.transpose * g * W = !![a,b,c,d; b,0,0,0; c,0,j,h; d,0,h,l])
    (hVert₀ : W 0 0 = 1) (hVert : ∀ i : Fin 3, W i.succ 0 = 0)
    (hg : g.det ≤ 0) (hb : 0 < b)
    (D : ℝ → ℝ) (s w : ℝ) (h₀ : 0 < D 0) (hD₀ : 0 ≤ D s) (hD : D s = j*l-h^2) :
    (Real.sqrt |g.det| * |(W.submatrix Fin.succ Fin.succ).det|) * (w/b) =
      normalizedRayArea D s * Real.sqrt (D 0) * w := by
  rw [← nullFlux_projected_det W hVert₀ hVert,
    nullFlux_volume_eq g W a b c d j h l hW hg hb.le (hD ▸ hD₀),
    ← hD, normalizedRayArea_mul_start h₀ s]
  field_simp

end
end EMClassification

#print axioms EMClassification.normalizedRayArea_mul_start
#print axioms EMClassification.nullFlux_cancel_vertical
