import GEODESIC_ACTUAL_NORMAL_GAUSS_R2

open Set Filter
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

theorem chartB_tendsto {G : Cov2} {D : Type*} {f : Filter D}
    {x u v : D → SpaceTimeModel} {p a b : SpaceTimeModel}
    (hp : MetricJetAt G p) (hx : Tendsto x f (𝓝 p))
    (hu : Tendsto u f (𝓝 a)) (hv : Tendsto v f (𝓝 b)) :
    Tendsto (fun t => chartB G (x t) (u t) (v t)) f (𝓝 (chartB G p a b)) := by
  simp only [chartB_eval]
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (((hp i j).continuousAt.tendsto).comp hx).mul
      ((((axisRead i).continuous.tendsto a).comp hu).mul
        (((axisRead j).continuous.tendsto b).comp hv))

namespace ActualNormalBox
variable {G : Cov2} {O : Set SpaceTimeModel} {z : SpaceTimeModel}
    {A : ActualChartIVP G O z} (B : ActualNormalBox A)
    {x y : SpaceTimeModel}

def world (x y : SpaceTimeModel) : ℝ :=
  chartB G x (B.log x y) (B.log x y)

def tip (x y : SpaceTimeModel) : SpaceTimeModel :=
  (A.unitArc (x,B.log x y) 1).2

theorem point_mem (hx : x ∈ Metric.ball z B.r) : x ∈ O := by
  have hv : ‖(0:SpaceTimeModel)‖ < B.δ := by rw [norm_zero];exact B.δ_pos
  have h := (A.unitArc_true (B.src x hx _ hv).2 0 (by norm_num)).1
  rw [A.unitArc_zero] at h
  exact h

theorem log_domain (hx : x ∈ Metric.ball z B.r) (hy : y ∈ Metric.ball z B.r) :
    (x,B.log x y) ∈ A.domain :=
  (B.src x hx _ ((B.velocity_small hx hy).trans (half_lt_self B.δ_pos))).2

theorem endpoint_log (hx : x ∈ Metric.ball z B.r) (hy : y ∈ Metric.ball z B.r) :
    A.endpoint x (B.log x y) = y := B.log_right hx hy

theorem tip_eq (hG : RegularSpray G O) (hx : x ∈ Metric.ball z B.r)
    (hy : y ∈ Metric.ball z B.r) :
    B.tip x y = fderiv ℝ (A.endpoint x) (B.log x y) (B.log x y) := by
  have h := B.radial_deriv hG hx ((B.velocity_small hx hy).trans
    (half_lt_self B.δ_pos)) 1 (by norm_num)
  rw [one_smul] at h
  exact h.symm

theorem tip_square (hg : RegularWrittenMetric G O)
    (hx : x ∈ Metric.ball z B.r) (hy : y ∈ Metric.ball z B.r) :
    chartB G y (B.tip x y) (B.tip x y) = B.world x y := by
  have h := B.energy_at hg hx
    ((B.velocity_small hx hy).trans (half_lt_self B.δ_pos)) (t:=1) (by norm_num)
  dsimp only at h
  rw [A.unitArc_one (B.log_domain hx hy),B.log_right hx hy] at h
  exact h

theorem log_continuous (hx : x ∈ Metric.ball z B.r) (hy : y ∈ Metric.ball z B.r) :
    ContinuousAt (fun w : GeodesicState => B.log w.1 w.2) (x,y) :=
  (B.log_regular hx hy).continuousAt

theorem tip_continuous (hx : x ∈ Metric.ball z B.r) (hy : y ∈ Metric.ball z B.r) :
    ContinuousAt (fun w : GeodesicState => B.tip w.1 w.2) (x,y) := by
  let P := fun w : GeodesicState => (w.1,B.log w.1 w.2)
  let S := geodesicStateScale A.T⁻¹
  have hp : ContinuousAt P (x,y) := continuousAt_fst.prodMk (B.log_continuous hx hy)
  have hc : ContinuousAt (fun a => A.arc a A.T) (S (P (x,y))) :=
    (A.arc_contDiffAt (B.log_domain hx hy) A.finalTime).continuousAt
  have hsp : ContinuousAt (S ∘ P) (x,y) := S.continuous.continuousAt.comp hp
  have he : ContinuousAt ((fun a => A.arc a A.T) ∘ (S ∘ P)) (x,y) := hc.tendsto.comp hsp.tendsto
  have hd := (geodesicStateScale A.T).continuous.continuousAt.comp he
  simp only [tip,ActualChartIVP.unitArc,mul_one]
  exact hd.snd

theorem world_continuous (hg : RegularWrittenMetric G O)
    (hx : x ∈ Metric.ball z B.r) (hy : y ∈ Metric.ball z B.r) :
    ContinuousAt (fun w : GeodesicState => B.world w.1 w.2) (x,y) := by
  have h := B.log_continuous hx hy
  exact chartB_tendsto ((hg x (B.point_mem hx)).1)
    (continuous_fst.tendsto (x,y)) h h

/-- First variation in the terminal event only. The curve through y
may be arbitrary differentiable; it need not be a geodesic. -/
theorem world_jet (hG : RegularSpray G O) (hg : RegularWrittenMetric G O)
    (hx : x ∈ Metric.ball z B.r) {c : ℝ → SpaceTimeModel} {t : ℝ}
    (hy : c t ∈ Metric.ball z B.r) {u : SpaceTimeModel} (hc : HasDerivAt c u t) :
    HasDerivAt (fun r => B.world x (c r)) (2 * chartB G (c t) (B.tip x (c t)) u) t := by
  let L := fun r => B.log x (c r)
  let J := fun w : GeodesicState => B.log w.1 w.2
  have h := (B.log_regular hx hy).differentiableAt (by decide)
  let a := fderiv ℝ J (x,c t) (0,u)
  have hL : HasDerivAt L a t := h.hasFDerivAt.comp_hasDerivAt_of_eq t
    ((hasDerivAt_const t x).prodMk hc) rfl
  let E := A.endpoint x
  have he : DifferentiableAt ℝ E (L t) :=
    (A.exp_regular (B.log_domain hx hy)).differentiableAt (by decide)
  have hEq : c =ᶠ[𝓝 t] E ∘ L := by
    filter_upwards [hc.continuousAt.eventually (Metric.isOpen_ball.eventually_mem hy)] with r hr
    exact (B.endpoint_log hx hr).symm
  have ha : fderiv ℝ E (L t) a = u :=
    ((he.hasFDerivAt.comp_hasDerivAt_of_eq t hL rfl).congr_of_eventuallyEq hEq).unique hc
  have hs := B.gauss hG hg hx ((B.velocity_small hx hy).trans (half_lt_self B.δ_pos)) a
  change chartB G (E (L t)) (fderiv ℝ E (L t) (L t)) (fderiv ℝ E (L t) a) =
    chartB G x (L t) a at hs
  have heL : E (L t) = c t := B.endpoint_log hx hy
  have ht : B.tip x (c t) = fderiv ℝ E (L t) (L t) := B.tip_eq hG hx hy
  rw [heL,←ht,ha] at hs
  rw [hs]
  obtain ⟨hjet,_,hsymm⟩ := hg x (B.point_mem hx)
  have hd := chartB_along G (fun _ => x) L L hjet (hasDerivAt_const t x) hL hL
  have hz : chartDB G x 0 (L t) (L t) = 0 := by simp [chartDB]
  rw [hz,zero_add,hsymm a (L t),←two_mul] at hd
  exact hd

end ActualNormalBox
end
end EMClassification
#print axioms EMClassification.ActualNormalBox.point_mem
#print axioms EMClassification.ActualNormalBox.endpoint_log
#print axioms EMClassification.ActualNormalBox.tip_eq
#print axioms EMClassification.ActualNormalBox.tip_square
#print axioms EMClassification.ActualNormalBox.log_continuous
#print axioms EMClassification.ActualNormalBox.tip_continuous
#print axioms EMClassification.ActualNormalBox.world_continuous
#print axioms EMClassification.ActualNormalBox.world_jet
#print axioms EMClassification.chartB_tendsto
