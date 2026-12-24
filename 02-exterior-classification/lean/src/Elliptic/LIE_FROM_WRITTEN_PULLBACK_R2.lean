import TOD4_CARTAN_TWO_R3
import GEODESIC_ACTUAL_NORMAL_ENERGY

/-! Infinitesimal stationarity obtained by differentiating the actual
bilinear pullback. The two moving tangent arguments contribute the two
lower-index terms in the original chart Lie derivative. -/
namespace EMClassification.Tod4
open Filter
open scoped Topology BigOperators
noncomputable section

theorem chartB_argRightAxis (B : Cov2) (x u : SpaceTimeModel) (j : Ix4) :
    chartB B x u (eAxis j) = ∑ a : Ix4, u a * B x a j := by
  calc
    _ = chartB B x (∑ a, u a • eAxis a) (eAxis j) :=
      congrArg (fun v => chartB B x v (eAxis j)) (sum_smul_eAxis u).symm
    _ = _ := by
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, chartB_axes]

theorem chartB_argLeftAxis (B : Cov2) (x u : SpaceTimeModel) (i : Ix4) :
    chartB B x (eAxis i) u = ∑ a : Ix4, u a * B x i a := by
  calc
    _ = chartB B x (eAxis i) (∑ a, u a • eAxis a) :=
      congrArg (fun v => chartB B x (eAxis i) v) (sum_smul_eAxis u).symm
    _ = _ := by
      simp only [map_sum, map_smul, smul_eq_mul, chartB_axes]

theorem chartDB_argAxes (B : Cov2) (x u : SpaceTimeModel) (i j : Ix4) :
    chartDB B x u (eAxis i) (eAxis j) =
      ∑ a : Ix4, u a * chartPartial (fun y => B y i j) x a := by
  have he (a b : Ix4) : eAxis a b = if b = a then 1 else 0 := rfl
  rw [chartDB_rows]
  simp only [he, mul_ite, mul_zero, mul_one]
  simp

/-- This theorem combines the same actual coordinate field with the
fixed real bilinear pullback, not a Lie-differentiated unknown that
is simply declared stationary. -/
theorem lieTwo_eq_zero_of_written_pullback
    (B : Cov2) (x : SpaceTimeModel) (V : SpaceTimeModel → SpaceTimeModel)
    (q : ℝ → SpaceTimeModel) (J : Ix4 → ℝ → SpaceTimeModel)
    (hB : MetricJetAt B x) (hV : DifferentiableAt ℝ V x)
    (hq0 : q 0 = x) (hq : HasDerivAt q (V x) 0)
    (hJ0 : ∀ i, J i 0 = eAxis i)
    (hJ : ∀ i, HasDerivAt (J i) (fderiv ℝ V x (eAxis i)) 0)
    (hinv : ∀ i j, (fun t => chartB B (q t) (J i t) (J j t)) =ᶠ[𝓝 (0:ℝ)]
      fun _ => chartB B x (eAxis i) (eAxis j)) (i j : Ix4) :
    lieTwo (fun y a => V y a) B x i j = 0 := by
  have hB0 : MetricJetAt B (q 0) := hq0.symm ▸ hB
  have hd := chartB_along B q (J i) (J j) hB0 hq (hJ i) (hJ j)
  have hz : HasDerivAt (fun t => chartB B (q t) (J i t) (J j t)) 0 0 :=
    (hasDerivAt_const (0:ℝ) (chartB B x (eAxis i) (eAxis j))).congr_of_eventuallyEq
      (hinv i j)
  have h := hd.unique hz
  rw [hq0, hJ0 i, hJ0 j, chartDB_argAxes, chartB_argRightAxis, chartB_argLeftAxis,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib] at h
  have hp (b a : Ix4) : chartPartial (fun y => V y a) x b = (fderiv ℝ V x (eAxis b)) a := by
    exact congrArg (fun L : SpaceTimeModel →L[ℝ] ℝ => L (eAxis b))
      ((axisRead a).hasFDerivAt.comp x hV.hasFDerivAt).fderiv
  simpa only [lieTwo, hp] using h

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.chartB_argRightAxis
#print axioms EMClassification.Tod4.chartB_argLeftAxis
#print axioms EMClassification.Tod4.chartDB_argAxes
#print axioms EMClassification.Tod4.lieTwo_eq_zero_of_written_pullback
