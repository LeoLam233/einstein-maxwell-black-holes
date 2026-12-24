import TOD4_METRIC_PARTIAL_RAISED_R3

/-! Covariant derivative of the raised, actual two-form, in the same
chart and Christoffel array.  This bridge produces the exact two slots
needed for the d* divergence read, without a separately prescribed
inverse metric or tensor derivative. -/
namespace EMClassification.Tod4
open scoped BigOperators Topology
noncomputable section

def chartLowerTwoNabla (G W : Cov2) (x : SpaceTimeModel) (a : Ix4) : Matrix Ix4 Ix4 ℝ :=
  let C := chartConnectionMatrix G x a
  chartMatrixPartial W x a - C.transpose * W x - W x * C

def chartUpperTwoNabla (G W : Cov2) (x : SpaceTimeModel) (a : Ix4) : Matrix Ix4 Ix4 ℝ :=
  let C := chartConnectionMatrix G x a
  chartMatrixPartial W x a + C * W x + W x * C.transpose

theorem actualChartMatrixJet_mul (A B : Cov2) (x : SpaceTimeModel)
    (hA : MetricJetAt A x) (hB : MetricJetAt B x) :
    MetricJetAt (fun y => A y * B y) x := by
  intro i j
  simp only [Matrix.mul_apply]
  apply DifferentiableAt.fun_sum
  intro k _
  exact (hA i k).mul (hB k j)

theorem actualMatrixPartial_raiseTwo (G W : Cov2) (x : SpaceTimeModel) (a : Ix4)
    (hW : MetricJetAt W x) (hQ : MetricJetAt (fun y => (G y)⁻¹) x) :
    let q := (G x)⁻¹
    let dq := chartMatrixPartial (fun y => (G y)⁻¹) x a
    chartMatrixPartial (raiseTwo G W) x a =
      dq*W x*q.transpose + q*(chartMatrixPartial W x a)*q.transpose + q*W x*dq.transpose := by
  let Q : Cov2 := fun y => (G y)⁻¹
  let q := Q x
  let dq := chartMatrixPartial Q x a
  have htrans : MetricJetAt (fun y => (Q y).transpose) x := fun i j => hQ j i
  have he : raiseTwo G W = (fun y => (Q y * W y) * (Q y).transpose) :=
    funext (raiseTwo_matrix_product G W)
  rw [he, chartMatrixPartial_mul _ _ _ _ (actualChartMatrixJet_mul Q W x hQ hW) htrans,
    chartMatrixPartial_mul Q W x a hQ hW]
  change (dq * W x + q * chartMatrixPartial W x a) * q.transpose +
    q * W x * dq.transpose = _
  rw [add_mul]

theorem actualCovariantDerivative_raiseTwo
    (G W : Cov2) (x : SpaceTimeModel) (a : Ix4) (h : MetricConnectionAt G x)
    (hG : MetricJetAt G x) (hW : MetricJetAt W x)
    (hInvJ : MetricJetAt (fun y => (G y)⁻¹) x)
    (hInv : ∀ᶠ y in 𝓝 x, IsUnit (G y).det) :
    chartUpperTwoNabla G (raiseTwo G W) x a =
      (G x)⁻¹ * chartLowerTwoNabla G W x a * ((G x)⁻¹).transpose := by
  unfold chartUpperTwoNabla chartLowerTwoNabla
  rw [actualMatrixPartial_raiseTwo G W x a hW hInvJ, raiseTwo_matrix_product G W x]
  exact covariantDerivative_raise_two_matrix ((G x)⁻¹)
    (chartMatrixPartial (fun y => (G y)⁻¹) x a) (W x) (chartMatrixPartial W x a)
    (chartConnectionMatrix G x a) (trueInverseMetricPartial_reads_connection G x a h hG hInvJ hInv)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualChartMatrixJet_mul
#print axioms EMClassification.Tod4.actualMatrixPartial_raiseTwo
#print axioms EMClassification.Tod4.actualCovariantDerivative_raiseTwo
