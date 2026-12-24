import NULL_AREA_WRITTEN_RAY_MATRIX_R2

open Set Filter Function
open scoped Topology BigOperators
namespace EMClassification
noncomputable section

theorem nullFluxWrittenProjectedDet (G : Cov2) (z k v w : SpaceTimeModel)
    (hs : ∀ a b, chartB G z a b = chartB G z b a)
    (hk : chartB G z k k = 0) (hv : chartB G z k v = 0) (hw : chartB G z k w = 0)
    (hdet : (G z).det ≤ 0) (hb : 0 < chartB G z (eAxis 0) k)
    (hArea : 0 ≤ rayGramDet (chartB G z v v) (chartB G z v w) (chartB G z w w)) :
    let W := nullFluxColumnMatrix k v w
    Real.sqrt |(G z).det| * |(W.submatrix Fin.succ Fin.succ).det| =
      chartB G z (eAxis 0) k *
        Real.sqrt (rayGramDet (chartB G z v v) (chartB G z v w) (chartB G z w w)) := by
  let W := nullFluxColumnMatrix k v w
  have hM := nullFluxColumnMatrix_gram G z k v w hs hk hv hw
  have h₀ : W 0 0 = 1 := rfl
  have hrest (i : Fin 3) : W i.succ 0 = 0 := by
    change eAxis 0 i.succ = 0
    simp [eAxis,Fin.succ_ne_zero]
  change Real.sqrt |(G z).det| * |(W.submatrix Fin.succ Fin.succ).det| = _
  rw [← nullFlux_projected_det W h₀ hrest]
  have hArea' : 0 ≤ chartB G z v v * chartB G z w w - (chartB G z v w)^2 := by
    simpa only [rayGramDet,pow_two] using hArea
  simpa only [rayGramDet,pow_two] using nullFlux_volume_eq _ W _ _ _ _ _ _ _ hM hdet hb.le hArea'

theorem nullFluxWrittenProjectedDet_zero_iff (G : Cov2) (z k v w : SpaceTimeModel)
    (hs : ∀ a b, chartB G z a b = chartB G z b a)
    (hk : chartB G z k k = 0) (hv : chartB G z k v = 0) (hw : chartB G z k w = 0)
    (hdet : (G z).det < 0) (hb : 0 < chartB G z (eAxis 0) k)
    (hArea : 0 ≤ rayGramDet (chartB G z v v) (chartB G z v w) (chartB G z w w)) :
    let W := nullFluxColumnMatrix k v w
    (W.submatrix Fin.succ Fin.succ).det = 0 ↔
      rayGramDet (chartB G z v v) (chartB G z v w) (chartB G z w w) = 0 := by
  let W := nullFluxColumnMatrix k v w
  let K := chartB G z (eAxis 0) k
  let Δ := rayGramDet (chartB G z v v) (chartB G z v w) (chartB G z w w)
  have hEq := nullFluxWrittenProjectedDet G z k v w hs hk hv hw hdet.le hb hArea
  have hρ : 0 < Real.sqrt |(G z).det| := Real.sqrt_pos.mpr (abs_pos.mpr hdet.ne)
  change (W.submatrix Fin.succ Fin.succ).det = 0 ↔ Δ = 0
  constructor
  · intro h
    have hZ : K * Real.sqrt Δ = 0 := by simpa only [W,K,Δ,h,abs_zero,mul_zero] using hEq.symm
    exact (Real.sqrt_eq_zero hArea).mp ((mul_eq_zero.mp hZ).resolve_left hb.ne')
  · intro h
    have hZ : Real.sqrt |(G z).det| * |(W.submatrix Fin.succ Fin.succ).det| = 0 := by
      rw [hEq,show rayGramDet (chartB G z v v) (chartB G z v w) (chartB G z w w) = 0 from h,
        Real.sqrt_zero,mul_zero]
    simpa only [abs_eq_zero] using (mul_eq_zero.mp hZ).resolve_left hρ.ne'

end
end EMClassification
#print axioms EMClassification.nullFluxWrittenProjectedDet
#print axioms EMClassification.nullFluxWrittenProjectedDet_zero_iff
