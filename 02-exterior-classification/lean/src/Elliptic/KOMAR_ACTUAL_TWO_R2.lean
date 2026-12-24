import TOD2_NORM_KILLING_TRANSPORT_R2
import TOD4_CARTAN_TWO_R3

/-! The lower-index form in the Komar identity really is d(T♭) for the
original field, not a two-form defined by an independently prescribed
formula.  Only same-metric compatibility and torsion are used below. -/
namespace EMClassification.Tod4
open Filter Function
open scoped ContDiff Topology
noncomputable section

def writtenKillingOne (G : Cov2) (V : SpaceTimeModel → SpaceTimeModel) : CoordOne :=
  fun y i => chartB G y (V y) (eAxis i)

def writtenKillingTwo (G : Cov2) (V : SpaceTimeModel → SpaceTimeModel) : Cov2 :=
  fun y i j => dOne (writtenKillingOne G V) y i j

theorem chartPartial_writtenKillingOne
    (G : Cov2) (V : SpaceTimeModel → SpaceTimeModel) (x : SpaceTimeModel)
    (h : MetricConnectionAt G x) (hV : DifferentiableAt ℝ V x) (i j : Ix4) :
    chartPartial (fun y => writtenKillingOne G V y j) x i =
      chartB G x (normChartNabla G V x (eAxis i)) (eAxis j) +
      chartB G x (V x) (chartGamma G x (eAxis i) (eAxis j)) := by
  let r := normChartLine x (eAxis i)
  have h0 : r 0 = x := by simp [r,normChartLine]
  have h00 : normChartLine x (eAxis i) 0 = x := h0
  have hs := h.pair_deriv (normChartLine_jet x (eAxis i)) h0
    (norm_chart_line_differentiates V (eAxis i) hV) (hasDerivAt_const (0:ℝ) (eAxis j))
  have hr : HasDerivAt (fun t => writtenKillingOne G V (r t) j)
      (chartB G x (normChartNabla G V x (eAxis i)) (eAxis j) +
      chartB G x (V x) (chartGamma G x (eAxis i) (eAxis j))) 0 := by
    simpa only [r,writtenKillingOne,normChartNabla,comp_apply,h00,zero_add] using hs
  have hd : DifferentiableAt ℝ (fun y => writtenKillingOne G V y j) x :=
    ((h.B.differentiableAt (by decide)).clm_apply hV).clm_apply (differentiableAt_const _)
  exact (norm_chart_line_differentiates _ (eAxis i) hd).unique hr

/-- Exact factor two with the original coordinate d-one orientation. -/
theorem writtenKillingTwo_eq_twoNabla
    (G : Cov2) (V : SpaceTimeModel → SpaceTimeModel) (x : SpaceTimeModel)
    (h : MetricConnectionAt G x) (hV : DifferentiableAt ℝ V x)
    (hk : normKillingNear G V x) (i j : Ix4) :
    writtenKillingTwo G V x i j = 2 * chartB G x (normChartNabla G V x (eAxis i)) (eAxis j) := by
  unfold writtenKillingTwo dOne
  rw [chartPartial_writtenKillingOne G V x h hV i j,
    chartPartial_writtenKillingOne G V x h hV j i, h.torsion (eAxis j) (eAxis i)]
  have hp := hk.self_of_nhds (eAxis i) (eAxis j)
  rw [h.symm (eAxis i) (normChartNabla G V x (eAxis j))] at hp
  linarith only [hp]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.chartPartial_writtenKillingOne
#print axioms EMClassification.Tod4.writtenKillingTwo_eq_twoNabla
