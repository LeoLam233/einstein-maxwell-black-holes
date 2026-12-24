import GEODESIC_ACTUAL_IMMERSION_KOSZUL_R6

open Set Function Filter
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- Metric equality on a full germ. Both coordinate changes and
the written stationary flow will be proved to satisfy this. -/
structure WrittenIsometryAt (G H : Cov2) (f : SpaceTimeModel → SpaceTimeModel)
    (x : SpaceTimeModel) : Prop where
  smooth : ContDiffAt ℝ (1+1) f x
  germ : ∀ᶠ y in 𝓝 x, ∀ v w, immersionMetric H f y v w = chartB G y v w

namespace WrittenIsometryAt
variable {G H : Cov2} {f : SpaceTimeModel → SpaceTimeModel} {x : SpaceTimeModel}
    (F : WrittenIsometryAt G H f x)

theorem pair (v w : SpaceTimeModel) (h : WrittenIsometryAt G H f x) :
    chartB H (f x) (fderiv ℝ f x v) (fderiv ℝ f x w) = chartB G x v w :=
  h.germ.self_of_nhds v w

include F

theorem metricDerivative (hg : MetricJetAt G x) (hh : MetricJetAt H (f x))
    (d v w : SpaceTimeModel) :
    immersionDM H f x d v w = chartDB G x d v w := by
  let r := fun t : ℝ => x + t • d
  have hr : HasDerivAt r d 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add x
  have h0 : r 0 = x := by simp [r]
  have hd := (immersionMetric_diff hh F.smooth v w).hasFDerivAt.comp_hasDerivAt_of_eq 0 hr h0.symm
  have hp : HasDerivAt (fun t => chartB G (r t) v w) (chartDB G x d v w) 0 := by
    have h := chartB_along G r _ _ (show MetricJetAt G (r 0) by rw [h0];exact hg)
      hr (hasDerivAt_const (0:ℝ) v) (hasDerivAt_const (0:ℝ) w)
    simpa only [h0,map_zero,zero_apply,add_zero] using h
  have ht : Tendsto r (𝓝 0) (𝓝 x) := h0 ▸ hr.continuousAt
  exact hd.unique (hp.congr_of_eventuallyEq
    ((ht.eventually F.germ).mono fun _ h => h v w))

theorem spray_pair (hg : MetricJetAt G x) (hd : (G x).det ≠ 0)
    (hh : MetricJetAt H (f x)) (he : (H (f x)).det ≠ 0)
    (hs : ∀ u v, chartB H (f x) u v = chartB H (f x) v u)
    (w v : SpaceTimeModel) :
    chartB H (f x) (fderiv ℝ f x w) (immersionA H f x v) =
      -chartB G x w (geodesicField G (x,v)).2 := by
  rw [immersionA_koszul hh he hs F.smooth,F.metricDerivative hg hh,F.metricDerivative hg hh,
    chartB_acceleration G x v w hd]
  ring

end WrittenIsometryAt
end
end EMClassification
#print axioms EMClassification.WrittenIsometryAt.pair
#print axioms EMClassification.WrittenIsometryAt.metricDerivative
#print axioms EMClassification.WrittenIsometryAt.spray_pair
