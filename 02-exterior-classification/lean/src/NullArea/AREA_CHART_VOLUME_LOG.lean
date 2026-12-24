import NULL_AREA_DET_AT_IDENTITY_R2
import NULL_AREA_DIVERGENCE_PRODUCT_RULE_R6
import NULL_AREA_CONNECTION_TRACE
import GEODESIC_ACTUAL_CONNECTION_DIFFERENTIAL

open Set Filter Function
open scoped Topology BigOperators
namespace EMClassification
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem det_deriv_actual_invertible {A : ℝ → Matrix ι ι ℝ}
    {D : Matrix ι ι ℝ} {t : ℝ} (hInv : IsUnit (A t).det)
    (h : ∀ i j, HasDerivAt (fun r => A r i j) (D i j) t) :
    HasDerivAt (fun r => (A r).det)
      ((A t).det * ∑ i, ((A t)⁻¹ * D) i i) t := by
  let P := (A t)⁻¹
  let B := fun r => P * A r
  have hB₀ : B t = 1 := Matrix.nonsing_inv_mul _ hInv
  have hB (i j : ι) : HasDerivAt (fun r => B r i j) ((P * D) i j) t := by
    simp only [B,Matrix.mul_apply]
    exact HasDerivAt.fun_sum (fun k _ => (h k j).const_mul (P i k))
  have hd := (det_deriv_at_identity hB₀ hB).const_mul (A t).det
  apply hd.congr_of_eventuallyEq
  filter_upwards [] with r
  have hh : A t * B r = A r := by
    dsimp only [B,P]
    rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hInv,one_mul]
  exact (congrArg Matrix.det hh).symm.trans (Matrix.det_mul _ _)

theorem chartVolume_log_partial (G : Cov2) (x : SpaceTimeModel) (j : Ix4)
    (hdet : (G x).det < 0) (hmetric : MetricJetAt G x)
    (hvol : DifferentiableAt ℝ (chartVolumeDensity G) x)
    (hsym : ∀ i b, ((G x)⁻¹) i b = ((G x)⁻¹) b i) :
    chartPartial (chartVolumeDensity G) x j =
      chartVolumeDensity G x * ∑ i, christoffel G x i i j := by
  let q := fun r : ℝ => x+r • eAxis j
  have hq₀ : q 0 = x := by simp [q]
  have hq : HasDerivAt q (eAxis j) 0 := by
    simpa only [id_eq,one_smul] using
      (((hasDerivAt_id' (0:ℝ)).smul_const (eAxis j)).const_add x)
  let D : Matrix Ix4 Ix4 ℝ := fun a b => chartPartial (fun y => G y a b) x j
  let A := G ∘ q
  let τ := ∑ i, ((G x)⁻¹ * D) i i
  have hM (i b : Ix4) : HasDerivAt (fun r => A r i b) (D i b) 0 :=
    ((hmetric i b).hasFDerivAt.comp_hasDerivAt_of_eq 0 hq hq₀.symm)
  have hn : (A 0).det < 0 := by simpa only [A,comp_apply,hq₀] using hdet
  have hd := det_deriv_actual_invertible (isUnit_iff_ne_zero.mpr hn.ne) hM
  have hd' : HasDerivAt (fun r => (A r).det) ((A 0).det * τ) 0 := by
    simpa only [τ,A,comp_apply,hq₀] using hd
  have hV := volumeSqrtAbs_deriv hd' hn rfl
  have hV' : HasDerivAt (fun t => chartVolumeDensity G (q t))
      (chartVolumeDensity G x * τ / 2) 0 := by
    simpa only [chartVolumeDensity,A,comp_apply,hq₀] using hV
  have hTrue := hvol.hasFDerivAt.comp_hasDerivAt_of_eq 0 hq hq₀.symm
  have he := hTrue.unique hV'
  have hτ : τ / 2 = ∑ i, christoffel G x i i j := by
    have htr := chartGamma_trace_metric G x j hsym
    exact htr.symm
  change chartPartial (chartVolumeDensity G) x j = _
  rw [show chartPartial (chartVolumeDensity G) x j = chartVolumeDensity G x * τ/2 from he]
  rw [mul_div_assoc,hτ]

end
end EMClassification

#print axioms EMClassification.det_deriv_actual_invertible
#print axioms EMClassification.chartVolume_log_partial
