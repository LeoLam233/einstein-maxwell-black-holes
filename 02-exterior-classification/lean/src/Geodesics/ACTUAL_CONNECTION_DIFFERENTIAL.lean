import GEODESIC_ACTUAL_PARALLEL_TRANSPORT_R4
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

open Set Function Filter
open scoped ContDiff Topology Manifold
namespace EMClassification
noncomputable section

theorem chart_metric_diff_eq {G : Cov2} {x : SpaceTimeModel}
    (h : MetricJetAt G x) (hd : DifferentiableAt ℝ (chartB G) x) (d u v : SpaceTimeModel) :
    fderiv ℝ (chartB G) x d u v = chartDB G x d u v := by
  let r := fun t : ℝ => x + t • d
  have h0 : r 0 = x := by simp [r]
  have hr : HasDerivAt r d 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add x
  have hB := HasFDerivAt.comp_hasDerivAt_of_eq (E:=ChartBilinear) 0 hd.hasFDerivAt hr h0.symm
  have hu := (hB.clm_apply (hasDerivAt_const (0:ℝ) u)).clm_apply (hasDerivAt_const (0:ℝ) v)
  simp only [map_zero,add_zero] at hu
  have hm := chartB_along G r _ _ (show MetricJetAt G (r 0) from h0.symm ▸ h) hr
    (hasDerivAt_const (0:ℝ) u) (hasDerivAt_const (0:ℝ) v)
  simp only [h0,map_zero,zero_apply,add_zero] at hm
  exact hu.unique hm

structure MetricConnectionAt (G : Cov2) (x : SpaceTimeModel) : Prop where
  B : ContDiffAt ℝ (1+1) (chartB G) x
  Γ : DifferentiableAt ℝ (chartGamma G) x
  symm : ∀ u v, chartB G x u v = chartB G x v u
  torsion : ∀ u v, chartGamma G x u v = chartGamma G x v u
  compat : ∀ᶠ z in 𝓝 x, ∀ d u v, fderiv ℝ (chartB G) z d u v =
    chartB G z (chartGamma G z d u) v + chartB G z u (chartGamma G z d v)

theorem actualMetricConnectionAt {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
    [IsManifold STModel 1 M] (g : MetricField M) (hg : SmoothTwoTensor g)
    (hL : LorentzSignature g) (p : M) (x : SpaceTimeModel) (hx : x ∈ (extChartAt STModel p).target) :
    MetricConnectionAt (coordTensor g p) x := by
  let U := (extChartAt STModel p).target
  have ho : IsOpen U := isOpen_extChartAt_target p
  have hb (z : SpaceTimeModel) (hz : z ∈ U) :
      ContDiffAt ℝ (1+1) (chartB (coordTensor g p)) z :=
    ((actualChartB_smooth g hg p).contDiffAt (ho.mem_nhds hz)).of_le (by simp)
  have ht (z : SpaceTimeModel) (u v : SpaceTimeModel) :
      chartGamma (coordTensor g p) z u v = chartGamma (coordTensor g p) z v u :=
    chartGamma_symm _ _ _ _ (fun i j k => by
      rw [show (fun y => coordTensor g p y i j) = (fun y => coordTensor g p y j i)
        from funext fun y => coordTensor_symm g hL p y i j])
  refine ⟨hb x hx, ((actualChartGamma_smooth g hg hL p).contDiffAt
    (ho.mem_nhds hx)).differentiableAt (by simp),chartB_symm g hL p x,ht x,?_⟩
  filter_upwards [ho.eventually_mem hx] with z hz
  intro d u v
  rw [chart_metric_diff_eq (actualMetricJetAt g hg p _ hz) ((hb z hz).differentiableAt (by decide))]
  exact chartGamma_compatible (actualWrittenMetric_det_ne_zero g hL p z hz)
    (coordTensor_symm g hL p) (chartB_symm g hL p z) d u v

end
end EMClassification

open Set Function Filter
open scoped ContDiff Topology Manifold
namespace EMClassification
noncomputable section

namespace MetricConnectionAt
variable {G : Cov2} {x : SpaceTimeModel} {t : ℝ} {c u v : ℝ → SpaceTimeModel}
    {a b d : SpaceTimeModel} (h : MetricConnectionAt G x)

include h

theorem pair_deriv (hc : HasDerivAt c d t) (hx : c t = x)
    (hu : HasDerivAt u a t) (hv : HasDerivAt v b t) :
    HasDerivAt (fun s => chartB G (c s) (u s) (v s))
      (chartB G x (a + chartGamma G x d (u t)) (v t) +
       chartB G x (u t) (b + chartGamma G x d (v t))) t := by
  have hd := HasFDerivAt.comp_hasDerivAt_of_eq (E:=ChartBilinear) t (h.B.differentiableAt (by decide)).hasFDerivAt hc hx.symm
  have hm := (hd.clm_apply hu).clm_apply hv
  simp only [comp_apply,hx,add_apply,h.compat.self_of_nhds] at hm
  convert hm using 1
  rw [map_add,add_apply,map_add]
  ring

theorem gamma_deriv (hc : HasDerivAt c d t) (hx : c t = x)
    (hu : HasDerivAt u a t) (hv : HasDerivAt v b t) :
    HasDerivAt (fun s => chartGamma G (c s) (u s) (v s))
      (fderiv ℝ (chartGamma G) x d (u t) (v t) +
        chartGamma G x a (v t) + chartGamma G x (u t) b) t := by
  have hd := HasFDerivAt.comp_hasDerivAt_of_eq (E:=ConnectionSlot) t h.Γ.hasFDerivAt hc hx.symm
  have hm := (hd.clm_apply hu).clm_apply hv
  simp only [comp_apply,hx,add_apply] at hm
  exact hm

theorem metric_scalar (d u v : SpaceTimeModel) :
    fderiv ℝ (fun y => chartB G y u v) x d =
      chartB G x (chartGamma G x u d) v + chartB G x u (chartGamma G x v d) := by
  let r := fun t : ℝ => x + t • d
  have h0 : r 0 = x := by simp [r]
  have hr : HasDerivAt r d 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add x
  have hf : DifferentiableAt ℝ (fun y => chartB G y u v) x :=
    ((h.B.differentiableAt (by decide)).clm_apply (differentiableAt_const _)).clm_apply
      (differentiableAt_const _)
  have h₁ := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hr h0.symm
  have h₂ := h.pair_deriv hr h0 (hasDerivAt_const (0:ℝ) u) (hasDerivAt_const (0:ℝ) v)
  rw [zero_add,zero_add,h.torsion d u,h.torsion d v] at h₂
  exact h₁.unique h₂

theorem second_slot (hn : ∀ᶠ y in 𝓝 x, MetricConnectionAt G y) (A B U V : SpaceTimeModel) :
    fderiv ℝ (fderiv ℝ (fun y => chartB G y U V)) x A B =
      (chartB G x (fderiv ℝ (chartGamma G) x A U B + chartGamma G x A (chartGamma G x U B)) V +
       chartB G x (chartGamma G x U B) (chartGamma G x A V)) +
      (chartB G x (chartGamma G x A U) (chartGamma G x V B) +
       chartB G x U (fderiv ℝ (chartGamma G) x A V B + chartGamma G x A (chartGamma G x V B))) := by
  let r := fun t : ℝ => x + t • A
  have h0 : r 0 = x := by simp [r]
  have hr : HasDerivAt r A 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const A).const_add x
  have ht (W : SpaceTimeModel) : HasDerivAt (fun t => chartGamma G (r t) W B)
      (fderiv ℝ (chartGamma G) x A W B) 0 := by
    have ht := h.gamma_deriv hr h0 (hasDerivAt_const (0:ℝ) W) (hasDerivAt_const (0:ℝ) B)
    simpa only [map_zero,zero_apply,add_zero] using ht
  have hl := h.pair_deriv hr h0 (ht U) (hasDerivAt_const (0:ℝ) V)
  have hr' := h.pair_deriv hr h0 (hasDerivAt_const (0:ℝ) U) (ht V)
  have hp := hl.add hr'
  simp only [h0,zero_add] at hp
  let f := fun y => chartB G y U V
  have hf : ContDiffAt ℝ (1+1) f x :=
    (h.B.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have hd := (hf.fderiv_right_succ.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hr h0.symm
  have he := hd.clm_apply (hasDerivAt_const (0:ℝ) B)
  simp only [map_zero,add_zero] at he
  apply he.unique
  refine hp.congr_of_eventuallyEq ?_
  have hn' : ∀ᶠ t in 𝓝 0, MetricConnectionAt G (r t) := hr.continuousAt.eventually (h0.symm ▸ hn)
  exact hn'.mono fun _ hm => hm.metric_scalar B U V

end MetricConnectionAt
end
end EMClassification
#print axioms EMClassification.chart_metric_diff_eq
#print axioms EMClassification.actualMetricConnectionAt
#print axioms EMClassification.MetricConnectionAt.pair_deriv
#print axioms EMClassification.MetricConnectionAt.gamma_deriv
#print axioms EMClassification.MetricConnectionAt.metric_scalar
#print axioms EMClassification.MetricConnectionAt.second_slot
