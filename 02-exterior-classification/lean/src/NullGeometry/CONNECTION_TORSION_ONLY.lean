import RAY_ACTUAL_PHASE_JET_R2
import NULL_AREA_STATIONARY_CONNECTION_MAP_R2

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification

variable {G H : Cov2} {f : SpaceTimeModel → SpaceTimeModel} {x : SpaceTimeModel}

/-- Only symmetry of the coordinate connection slots is actually
needed in the polarization. This pays changes to our affine chart
without requiring a second independently postulated metric. -/
theorem nullArea_connection_of_diagonal_torsion (hf : ContDiffAt ℝ (1+1) f x)
    (hg : ∀ u v, chartGamma G x u v = chartGamma G x v u)
    (hh : ∀ u v, chartGamma H (f x) u v = chartGamma H (f x) v u)
    (h : ∀ v, immersionA H f x v = fderiv ℝ f x (chartGamma G x v v)) :
    ConnectionMap G H f x := by
  intro u v
  have hs := hf.isSymmSndFDerivAt (by simp;decide) v u
  have h1 := h u
  have h2 := h v
  have h3 := h (u+v)
  simp only [immersionA,chartGamma_geodesic,sub_neg_eq_add,map_add,add_apply,hs,
    hg v u,hh (fderiv ℝ f x v) (fderiv ℝ f x u)] at h1 h2 h3
  have hdouble {a b : SpaceTimeModel} (he : a + a = b + b) : a = b := by
    apply (smul_right_injective SpaceTimeModel (by norm_num : (2:ℝ) ≠ 0))
    change (2:ℝ) • a = (2:ℝ) • b
    rw [two_smul,two_smul]
    exact he
  apply hdouble
  rw [← h1,← h2] at h3
  let a := fderiv ℝ (fderiv ℝ f) x u u + chartGamma H (f x) (fderiv ℝ f x u) (fderiv ℝ f x u)
  let b := fderiv ℝ (fderiv ℝ f) x v v + chartGamma H (f x) (fderiv ℝ f x v) (fderiv ℝ f x v)
  generalize hD : fderiv ℝ (fderiv ℝ f) x u v = d at h3 ⊢
  generalize hC : chartGamma H (f x) (fderiv ℝ f x u) (fderiv ℝ f x v) = c at h3 ⊢
  generalize hF : fderiv ℝ f x (chartGamma G x u v) = g at h3 ⊢
  have hs' : (a+b) + ((d+c)+(d+c)) = (a+b) + (g+g) := by
    unfold a b
    apply sub_eq_zero.mp
    have h0 := sub_eq_zero.mpr h3
    exact Eq.trans (by abel) h0
  exact add_left_cancel hs'

theorem nullArea_writtenIsometry_connection_map {G H : Cov2}
    {f : SpaceTimeModel → SpaceTimeModel} {x : SpaceTimeModel}
    (hi : WrittenIsometryAt G H f x)
    (hg : MetricJetAt G x) (hd : (G x).det ≠ 0)
    (hh : MetricJetAt H (f x)) (he : (H (f x)).det ≠ 0)
    (hs : ∀ u v, chartB H (f x) u v = chartB H (f x) v u)
    (hΓ : ∀ u v, chartGamma G x u v = chartGamma G x v u)
    (hΓ' : ∀ u v, chartGamma H (f x) u v = chartGamma H (f x) v u)
    (hSur : Surjective (fderiv ℝ f x))
    (hND : ∀ a b : SpaceTimeModel, (∀ w, chartB H (f x) w a = chartB H (f x) w b) → a = b) :
    ConnectionMap G H f x := by
  apply nullArea_connection_of_diagonal_torsion hi.smooth hΓ hΓ'
  intro v
  apply hND
  intro w
  obtain ⟨u,rfl⟩ := hSur w
  have hm := hi.spray_pair hg hd hh he hs u v
  have ht := hi.pair u (chartGamma G x v v)
  rw [chartGamma_geodesic,map_neg,neg_neg] at hm
  exact hm.trans ht.symm

end EMClassification
#print axioms EMClassification.nullArea_connection_of_diagonal_torsion
#print axioms EMClassification.nullArea_writtenIsometry_connection_map
