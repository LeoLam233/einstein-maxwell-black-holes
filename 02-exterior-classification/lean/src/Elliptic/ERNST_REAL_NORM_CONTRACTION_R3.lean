import TOD4_KOMAR_ACTUAL_TWO_R2

/-! C30R df = i_T d(T♭) on the same actual stationary data.  This
reads the real part of the candidate Ernst differential, and makes
no division by f, which may vanish at a static limit. -/
namespace EMClassification.Tod4
open Filter Function
open scoped BigOperators Topology
noncomputable section

def writtenStationaryNorm (G : Cov2) (V : SpaceTimeModel → SpaceTimeModel)
    (y : SpaceTimeModel) : ℝ :=
  -chartB G y (V y) (V y)

theorem writtenStationaryNorm_derivative
    (G : Cov2) (V : SpaceTimeModel → SpaceTimeModel) (x : SpaceTimeModel)
    (h : MetricConnectionAt G x) (hV : DifferentiableAt ℝ V x) (i : Ix4) :
    chartPartial (writtenStationaryNorm G V) x i =
      -(2 * chartB G x (normChartNabla G V x (eAxis i)) (V x)) := by
  let r := normChartLine x (eAxis i)
  have h0 : normChartLine x (eAxis i) 0 = x := by simp [normChartLine]
  have hD := norm_chart_line_differentiates V (eAxis i) hV
  have hpair := (h.pair_deriv (normChartLine_jet x (eAxis i)) h0 hD hD).const_mul (-1)
  have hp : HasDerivAt (writtenStationaryNorm G V ∘ r)
      (-(2 * chartB G x (normChartNabla G V x (eAxis i)) (V x))) 0 := by
    have hsym := h.symm (V x) (normChartNabla G V x (eAxis i))
    have hsq : chartB G x (normChartNabla G V x (eAxis i)) (V x) +
        chartB G x (V x) (normChartNabla G V x (eAxis i)) =
        2 * chartB G x (normChartNabla G V x (eAxis i)) (V x) := by
      rw [hsym]
      ring
    rw [← hsq]
    simpa only [writtenStationaryNorm,Function.comp_def,r,h0,normChartNabla,neg_one_mul] using hpair
  have hd : DifferentiableAt ℝ (writtenStationaryNorm G V) x :=
    (((h.B.differentiableAt (by decide)).clm_apply hV).clm_apply hV).neg
  exact (norm_chart_line_differentiates _ (eAxis i) hd).unique hp

theorem writtenStationaryNorm_d_equals_KillingContract
    (G : Cov2) (V : SpaceTimeModel → SpaceTimeModel) (x : SpaceTimeModel)
    (h : MetricConnectionAt G x) (hV : DifferentiableAt ℝ V x)
    (hK : normKillingNear G V x) (j : Ix4) :
    contractTwo (fun y a => V y a) (writtenKillingTwo G V) x j =
      chartPartial (writtenStationaryNorm G V) x j := by
  let N : SpaceTimeModel →L[ℝ] SpaceTimeModel :=
    fderiv ℝ V x +
      (ContinuousLinearMap.apply ℝ SpaceTimeModel (V x)).comp (chartGamma G x)
  let L := (ContinuousLinearMap.apply ℝ ℝ (eAxis j)).comp ((chartB G x).comp N)
  have hL (z : SpaceTimeModel) :
      L z = chartB G x (normChartNabla G V x z) (eAxis j) := rfl
  have hsum : (∑ a : Ix4, V x a * chartB G x (normChartNabla G V x (eAxis a)) (eAxis j)) =
      chartB G x (normChartNabla G V x (V x)) (eAxis j) := by
    calc
      _ = ∑ a : Ix4, V x a * L (eAxis a) := by simp only [hL]
      _ = L (∑ a : Ix4, V x a • eAxis a) := by simp only [map_sum,map_smul,smul_eq_mul]
      _ = L (V x) := congrArg L (sum_smul_eAxis (V x))
      _ = _ := hL _
  have hk := hK.self_of_nhds (V x) (eAxis j)
  rw [h.symm (V x) (normChartNabla G V x (eAxis j))] at hk
  unfold contractTwo
  simp only [writtenKillingTwo_eq_twoNabla G V x h hV hK]
  rw [writtenStationaryNorm_derivative G V x h hV j]
  calc
    _ = 2 * ∑ a : Ix4, V x a * chartB G x (normChartNabla G V x (eAxis a)) (eAxis j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = _ := by rw [hsum]; linarith only [hk]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.writtenStationaryNorm_derivative
#print axioms EMClassification.Tod4.writtenStationaryNorm_d_equals_KillingContract
