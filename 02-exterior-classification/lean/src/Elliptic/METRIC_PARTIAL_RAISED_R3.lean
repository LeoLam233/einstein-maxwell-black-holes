import TOD4_RAISED_NABLA_MATRIX
import TOD4_LIE_FROM_WRITTEN_PULLBACK_R2
import TOD4_CORRECTED_KILLING_FORMS_R2
import GEODESIC_ACTUAL_CONNECTION_DIFFERENTIAL

/-! Actual chart jets of g⁻¹, using differentiation of its inverse
identity and the same coordinate Christoffel symbol as C30R. -/
namespace EMClassification.Tod4
open Filter Set
open scoped Topology BigOperators
noncomputable section

def chartMatrixPartial (G : Cov2) (x : SpaceTimeModel) (a : Ix4) : Matrix Ix4 Ix4 ℝ :=
  fun i j => chartPartial (fun y => G y i j) x a

def chartConnectionMatrix (G : Cov2) (x : SpaceTimeModel) (a : Ix4) : Matrix Ix4 Ix4 ℝ :=
  fun i j => chartGamma G x (eAxis a) (eAxis j) i

private theorem partialFiniteSum (f : Ix4 → SpaceTimeModel → ℝ)
    (x : SpaceTimeModel) (a : Ix4) (hf : ∀ i, DifferentiableAt ℝ (f i) x) :
    chartPartial (fun y => ∑ i : Ix4, f i y) x a =
      ∑ i : Ix4, chartPartial (f i) x a := by
  unfold chartPartial
  simpa only [sum_apply] using congrArg (fun D : SpaceTimeModel →L[ℝ] ℝ => D (eAxis a))
    (fderiv_fun_sum (u:=(Finset.univ : Finset Ix4)) (fun i _ => hf i))

theorem chartMatrixPartial_mul (A B : Cov2) (x : SpaceTimeModel) (a : Ix4)
    (hA : MetricJetAt A x) (hB : MetricJetAt B x) :
    chartMatrixPartial (fun y => A y * B y) x a =
      chartMatrixPartial A x a * B x + A x * chartMatrixPartial B x a := by
  ext i j
  let P (b : Ix4) (y : SpaceTimeModel) := A y i b * B y b j
  have hP (b : Ix4) : DifferentiableAt ℝ (P b) x := (hA i b).mul (hB b j)
  change chartPartial (fun y => ∑ b : Ix4, P b y) x a =
    (∑ b : Ix4, chartPartial (fun y => A y i b) x a * B x b j) +
    (∑ b : Ix4, A x i b * chartPartial (fun y => B y b j) x a)
  rw [partialFiniteSum _ _ _ hP, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  exact chartPartial_product (fun y => A y i b) (fun y => B y b j) x a (hA i b) (hB b j)

theorem trueMetricPartial_reads_connectionMatrix
    (G : Cov2) (x : SpaceTimeModel) (a : Ix4) (h : MetricConnectionAt G x) :
    chartMatrixPartial G x a =
      (chartConnectionMatrix G x a).transpose * G x + G x * chartConnectionMatrix G x a := by
  ext i j
  have hq := h.metric_scalar (eAxis a) (eAxis i) (eAxis j)
  rw [h.torsion (eAxis i) (eAxis a),h.torsion (eAxis j) (eAxis a)] at hq
  have hh : (fun y => chartB G y (eAxis i) (eAxis j)) = (fun y => G y i j) :=
    funext fun y => chartB_axes G y i j
  rw [hh] at hq
  simp only [chartB_argRightAxis,chartB_argLeftAxis] at hq
  unfold chartMatrixPartial chartConnectionMatrix
  change fderiv ℝ (fun y => G y i j) x (eAxis a) =
    (∑ b : Ix4, chartGamma G x (eAxis a) (eAxis i) b * G x b j) +
    (∑ b : Ix4, G x i b * chartGamma G x (eAxis a) (eAxis j) b)
  rw [hq]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  exact mul_comm _ _

theorem trueInverseMetricPartial_reads_connection
    (G : Cov2) (x : SpaceTimeModel) (a : Ix4) (h : MetricConnectionAt G x)
    (hG : MetricJetAt G x) (hInvJ : MetricJetAt (fun y => (G y)⁻¹) x)
    (hInv : ∀ᶠ y in 𝓝 x, IsUnit (G y).det) :
    let Q := (G x)⁻¹
    let A := chartConnectionMatrix G x a
    chartMatrixPartial (fun y => (G y)⁻¹) x a = -(A*Q + Q*A.transpose) := by
  let B : Cov2 := fun y => (G y)⁻¹
  let Q := (G x)⁻¹
  let A := chartConnectionMatrix G x a
  have hprod : chartMatrixPartial (fun y => B y * G y) x a = 0 := by
    ext i j
    have he : (fun y => (B y * G y) i j) =ᶠ[𝓝 x] fun _ => (1 : Matrix Ix4 Ix4 ℝ) i j :=
      hInv.mono fun y hy => congrArg (fun M : Matrix Ix4 Ix4 ℝ => M i j) (Matrix.nonsing_inv_mul _ hy)
    change chartPartial (fun y => (B y * G y) i j) x a = 0
    unfold chartPartial
    rw [he.fderiv_eq]
    simp
  rw [chartMatrixPartial_mul B G x a hInvJ hG] at hprod
  exact inverseMetricDerivative_from_compat (G x) Q (chartMatrixPartial G x a)
    (chartMatrixPartial B x a) A
    (Matrix.nonsing_inv_mul _ hInv.self_of_nhds) (Matrix.mul_nonsing_inv _ hInv.self_of_nhds)
    hprod (trueMetricPartial_reads_connectionMatrix G x a h)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.chartMatrixPartial_mul
#print axioms EMClassification.Tod4.trueMetricPartial_reads_connectionMatrix
#print axioms EMClassification.Tod4.trueInverseMetricPartial_reads_connection
