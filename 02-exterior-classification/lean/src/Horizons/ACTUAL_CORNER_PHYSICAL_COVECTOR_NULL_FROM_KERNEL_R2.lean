import NULL_AREA_GRADIENT_READ

open Set Filter Function
namespace EMClassification
noncomputable section

/-- A nonzero null tangent perpendicular to an actual codimension-one
graph yields nullity of its exact written conormal. This version is
independent of how the same tangent was reparametrized. -/
theorem horizon_corner_physical_covector_null_of_metric_tangent
    (G : Cov2) (x time k : SpaceTimeModel) (hDet : IsUnit (G x).det)
    (q : SpaceTimeModel →L[ℝ] ℝ) (hOne : q time = 1)
    (hk : k ≠ 0) (hKt : q k = 0)
    (hPerp : ∀ u, q u = 0 → chartB G x u k = 0)
    (hNondeg : ∀ u, (∀ v, chartB G x v u = 0) → u = 0) :
    chartB G x (chartGradient G q x) (chartGradient G q x) = 0 := by
  let a := chartB G x time k
  have hRead (v : SpaceTimeModel) : chartB G x v k = a*q v := by
    have hZ : q (v-q v • time) = 0 := by simp [hOne]
    have hV := hPerp _ hZ
    rw [map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul] at hV
    dsimp only [a]
    linarith only [hV]
  have ha : a ≠ 0 := by
    intro h
    exact hk (hNondeg k (fun v => by rw [hRead,h,zero_mul]))
  let w := chartGradient G q x
  have hPair (v : SpaceTimeModel) : chartB G x v w = q v := by
    rw [chartGradient_pair _ _ _ _ hDet, q.hasFDerivAt.fderiv]
  have hw : k = a • w := by
    have h := hNondeg (k-a • w) (fun v => by
      rw [map_sub,map_smul,smul_eq_mul,hRead,hPair]
      ring)
    exact sub_eq_zero.mp h
  have hqw : q w = 0 := by
    rw [hw,map_smul,smul_eq_mul] at hKt
    exact (mul_eq_zero.mp hKt).resolve_left ha
  exact (hPair w).trans hqw

/-- Nondegeneracy from the actual written inverse matrix, using coordinate
linear probes and the same chartGradient pairing. -/
theorem horizon_corner_original_metric_right_nondegenerate
    (G : Cov2) (x u : SpaceTimeModel) (hDet : IsUnit (G x).det)
    (hSym : ∀ a b, chartB G x a b = chartB G x b a)
    (hZero : ∀ v, chartB G x v u = 0) : u = 0 := by
  ext i
  let q : SpaceTimeModel →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Ix4 => ℝ) i
  have h := chartGradient_pair G q x u hDet
  rw [q.hasFDerivAt.fderiv, hSym, hZero] at h
  exact h.symm


end
end EMClassification
#print axioms EMClassification.horizon_corner_physical_covector_null_of_metric_tangent

#print axioms EMClassification.horizon_corner_original_metric_right_nondegenerate
