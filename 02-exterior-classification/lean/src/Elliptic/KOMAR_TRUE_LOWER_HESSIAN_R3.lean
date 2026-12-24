import TOD4_KOMAR_ACTUAL_TWO_R2
import TOD4_LIE_FROM_WRITTEN_PULLBACK_R2

/-! Second derivative of the actual Killing one-form read in the
original connection.  The two lower Christoffel slots are both carried
through the derivative before any contraction or use of Ricci. -/
namespace EMClassification.Tod4
open Filter Set Function
open scoped Topology BigOperators ContDiff
noncomputable section

def writtenNablaLinear (G : Cov2) (V : SpaceTimeModel → SpaceTimeModel) (x : SpaceTimeModel) :
    SpaceTimeModel →L[ℝ] SpaceTimeModel :=
  fderiv ℝ V x + (ContinuousLinearMap.apply ℝ SpaceTimeModel (V x)).comp (chartGamma G x)

theorem writtenNablaLinear_reads (G : Cov2) (V : SpaceTimeModel → SpaceTimeModel)
    (x u : SpaceTimeModel) : writtenNablaLinear G V x u = normChartNabla G V x u := rfl

theorem normNabla_axis_expand (G : Cov2) (V : SpaceTimeModel → SpaceTimeModel)
    (x u : SpaceTimeModel) :
    normChartNabla G V x u = ∑ i : Ix4, u i • normChartNabla G V x (eAxis i) := by
  calc
    _ = writtenNablaLinear G V x u := (writtenNablaLinear_reads G V x u).symm
    _ = writtenNablaLinear G V x (∑ i : Ix4, u i • eAxis i) :=
      congrArg (writtenNablaLinear G V x) (sum_smul_eAxis u).symm
    _ = _ := by simp only [map_sum,map_smul,writtenNablaLinear_reads]

theorem writtenKillingTwo_eq_twoNabla_point
    (G : Cov2) (V : SpaceTimeModel → SpaceTimeModel) (x : SpaceTimeModel)
    (h : MetricConnectionAt G x) (hV : DifferentiableAt ℝ V x)
    (hk : ∀ A B, chartB G x (normChartNabla G V x A) B +
      chartB G x A (normChartNabla G V x B) = 0)
    (i j : Ix4) :
    writtenKillingTwo G V x i j = 2 * chartB G x (normChartNabla G V x (eAxis i)) (eAxis j) := by
  unfold writtenKillingTwo dOne
  rw [chartPartial_writtenKillingOne G V x h hV i j,
    chartPartial_writtenKillingOne G V x h hV j i, h.torsion (eAxis j) (eAxis i)]
  have hp := hk (eAxis i) (eAxis j)
  rw [h.symm (eAxis i) (normChartNabla G V x (eAxis j))] at hp
  linarith only [hp]

theorem writtenKillingTwo_grad_twoLowerSlots
    (G : Cov2) (V : SpaceTimeModel → SpaceTimeModel) (x : SpaceTimeModel)
    (h : MetricConnectionAt G x) (hV : ContDiffAt ℝ (1+1) V x)
    (hNear : ∀ᶠ y in 𝓝 x, MetricConnectionAt G y ∧ DifferentiableAt ℝ V y)
    (hK : normKillingNear G V x) (a b c : Ix4) :
    let B := writtenKillingTwo G V
    let Γ := chartGamma G x (eAxis a)
    chartPartial (fun y => B y b c) x a -
        (∑ i : Ix4, Γ (eAxis b) i * B x i c) -
        (∑ i : Ix4, Γ (eAxis c) i * B x b i) =
      2 * chartB G x (normChartNablaTwo G V x (eAxis a) (eAxis b)) (eAxis c) := by
  let B := writtenKillingTwo G V
  let N : SpaceTimeModel → SpaceTimeModel := fun y => normChartNabla G V y (eAxis b)
  let P : SpaceTimeModel → ℝ := fun y => chartB G y (N y) (eAxis c)
  let Γ := chartGamma G x (eAxis a)
  have he : (fun y => B y b c) =ᶠ[𝓝 x] fun y => 2 * P y := by
    filter_upwards [hNear,hK] with y hy hyK
    exact writtenKillingTwo_eq_twoNabla_point G V y hy.1 hy.2 hyK b c
  have hQ : DifferentiableAt ℝ N x := norm_chart_nabla_regular h hV (eAxis b)
  have hP : DifferentiableAt ℝ P x :=
    ((h.B.differentiableAt (by decide)).clm_apply hQ).clm_apply (differentiableAt_const (eAxis c))
  have hp₁ := h.pair_deriv (normChartLine_jet x (eAxis a)) (by simp [normChartLine])
    (norm_chart_line_differentiates N (eAxis a) hQ) (hasDerivAt_const (0:ℝ) (eAxis c))
  have h0 : normChartLine x (eAxis a) 0 = x := by simp [normChartLine]
  have hp₂ : HasDerivAt (P ∘ normChartLine x (eAxis a))
      (chartB G x (normChartNabla G N x (eAxis a)) (eAxis c) +
        chartB G x (N x) (Γ (eAxis c))) 0 := by
    change HasDerivAt (fun t => P (normChartLine x (eAxis a) t)) _ _
    simpa only [P,normChartNabla,comp_apply,h0,zero_add,Γ] using hp₁
  have hd : chartPartial (fun y => B y b c) x a =
      2 * (chartB G x (normChartNabla G N x (eAxis a)) (eAxis c) +
        chartB G x (N x) (Γ (eAxis c))) := by
    have hh := (norm_chart_line_differentiates P (eAxis a) hP).unique hp₂
    unfold chartPartial
    rw [he.fderiv_eq, (hP.hasFDerivAt.const_mul 2).fderiv,smul_apply,smul_eq_mul,hh]
  have hk (i j : Ix4) : B x i j = 2 * chartB G x (normChartNabla G V x (eAxis i)) (eAxis j) :=
    writtenKillingTwo_eq_twoNabla G V x h (hV.differentiableAt (by decide)) hK i j
  have hΓb : (∑ i : Ix4, Γ (eAxis b) i * B x i c) =
      2 * chartB G x (normChartNabla G V x (Γ (eAxis b))) (eAxis c) := by
    rw [normNabla_axis_expand G V x (Γ (eAxis b))]
    simp only [hk,map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hΓc : (∑ i : Ix4, Γ (eAxis c) i * B x b i) =
      2 * chartB G x (N x) (Γ (eAxis c)) := by
    have he : chartB G x (N x) (Γ (eAxis c)) =
        ∑ i : Ix4, Γ (eAxis c) i * chartB G x (N x) (eAxis i) := by
      calc
        _ = chartB G x (N x) (∑ i : Ix4, Γ (eAxis c) i • eAxis i) :=
          congrArg (chartB G x (N x)) (sum_smul_eAxis (Γ (eAxis c))).symm
        _ = _ := by simp only [map_sum,map_smul,smul_eq_mul]
    rw [he]
    simp only [hk,N,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  dsimp only
  change chartPartial (fun y => B y b c) x a - _ - _ = _
  rw [hd,hΓb,hΓc]
  unfold normChartNablaTwo
  change _ = 2 * chartB G x (normChartNabla G N x (eAxis a) -
    normChartNabla G V x (Γ (eAxis b))) (eAxis c)
  rw [map_sub,sub_apply]
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.normNabla_axis_expand
#print axioms EMClassification.Tod4.writtenKillingTwo_eq_twoNabla_point
#print axioms EMClassification.Tod4.writtenKillingTwo_grad_twoLowerSlots