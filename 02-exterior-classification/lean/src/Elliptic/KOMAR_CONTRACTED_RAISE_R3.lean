import TOD2_NORM_CURVATURE_RICCI_LINK_R2
import TOD4_COVARIANT_DERIVATIVE_RAISE_TWO_R3
import TOD4_KOMAR_TRUE_LOWER_HESSIAN_R3
import TOD4_KOMAR_HESSIAN_READ_R2
import NULL_AREA_ACTUAL_WEIGHTED_DIVERGENCE_R3

/-! All contractions in Komar use the actual inverse and connection;
the antisymmetric raised form kills only its second connection slot. -/
namespace EMClassification.Tod4
open Filter Set Function
open scoped Topology BigOperators ContDiff
noncomputable section

def trueTwoColumn (B : Cov2) (c : Ix4) (x : SpaceTimeModel) : SpaceTimeModel :=
  WithLp.toLp 2 (fun a : Ix4 => B x a c)

theorem chartUpperTwoTrace_divergence
    (G B : Cov2) (x : SpaceTimeModel) (c : Ix4)
    (hT : ∀ u v, chartGamma G x u v = chartGamma G x v u)
    (hSkew : ∀ a b, B x a b = -B x b a) :
    (∑ a : Ix4, chartUpperTwoNabla G B x a a c) =
      chartVectorDivergence G (trueTwoColumn B c) x := by
  let C : ℝ := ∑ a : Ix4, ∑ j : Ix4, B x a j * chartGamma G x (eAxis a) (eAxis j) c
  have hC : C = -C := by
    calc
      _ = (∑ a : Ix4, ∑ j : Ix4, B x j a * chartGamma G x (eAxis j) (eAxis a) c) := Finset.sum_comm
      _ = _ := by
        unfold C
        simp only [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro j _
        rw [hSkew j a,hT (eAxis j) (eAxis a),neg_mul]
  have hc : C = 0 := by linarith only [hC]
  unfold chartUpperTwoNabla chartVectorDivergence
  simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,
    chartMatrixPartial,chartConnectionMatrix,norm_chartGamma_axes]
  have hC' : (∑ a : Ix4, ∑ j : Ix4, B x a j * christoffel G x c a j) = 0 := by
    simpa only [C,norm_chartGamma_axes] using hc
  rw [Finset.sum_add_distrib,hC',add_zero]
  rfl

theorem chartLowerKillingNabla_reads_actual_hessian
    (G : Cov2) (V : SpaceTimeModel → SpaceTimeModel) (x : SpaceTimeModel)
    (h : MetricConnectionAt G x) (hV : ContDiffAt ℝ (1+1) V x)
    (hNear : ∀ᶠ y in 𝓝 x, MetricConnectionAt G y ∧ DifferentiableAt ℝ V y)
    (hK : normKillingNear G V x) (a b c : Ix4) :
    chartLowerTwoNabla G (writtenKillingTwo G V) x a b c =
      2 * chartB G x (normChartNablaTwo G V x (eAxis a) (eAxis b)) (eAxis c) := by
  let B := writtenKillingTwo G V
  let Γ := chartGamma G x (eAxis a)
  let A := chartConnectionMatrix G x a
  have h₁ : (A.transpose*B x) b c = ∑ d : Ix4, Γ (eAxis b) d * B x d c := rfl
  have h₂ : (B x*A) b c = ∑ d : Ix4, Γ (eAxis c) d * B x b d := by
    change (∑ d : Ix4, B x b d * Γ (eAxis c) d) = _
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  change chartPartial (fun y => B y b c) x a - (A.transpose*B x) b c - (B x*A) b c = _
  rw [h₁,h₂]
  exact writtenKillingTwo_grad_twoLowerSlots G V x h hV hNear hK a b c
theorem raise_contract_actual_lower (q : Matrix Ix4 Ix4 ℝ)
    (H : Ix4 → Ix4 → Ix4 → ℝ) (c : Ix4) :
    (∑ a : Ix4, (q * Matrix.of (fun b d : Ix4 => 2*H a b d) * q.transpose) a c) =
      2 * ∑ d : Ix4, q c d * inversePairTrace q (fun a b => H a b d) := by
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul,inversePairTrace,Finset.mul_sum,Matrix.of_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem originalKomarRaisedDivergence_reads_hessian
    (G : Cov2) (V : SpaceTimeModel → SpaceTimeModel) (x : SpaceTimeModel)
    (h : MetricConnectionAt G x) (hV : ContDiffAt ℝ (1+1) V x)
    (hNear : ∀ᶠ y in 𝓝 x, MetricConnectionAt G y ∧ DifferentiableAt ℝ V y)
    (hK : normKillingNear G V x)
    (hG : MetricJetAt G x)
    (hB : MetricJetAt (writtenKillingTwo G V) x)
    (hQ : MetricJetAt (fun y => (G y)⁻¹) x)
    (hInv : ∀ᶠ y in 𝓝 x, IsUnit (G y).det) (c : Ix4) :
    let B := writtenKillingTwo G V
    let H := fun a b d : Ix4 =>
      chartB G x (normChartNablaTwo G V x (eAxis a) (eAxis b)) (eAxis d)
    chartVectorDivergence G (trueTwoColumn (raiseTwo G B) c) x =
      2 * ∑ d : Ix4, ((G x)⁻¹) c d * inversePairTrace ((G x)⁻¹) (fun a b => H a b d) := by
  let B := writtenKillingTwo G V
  let q := (G x)⁻¹
  let H := fun a b d : Ix4 =>
      chartB G x (normChartNablaTwo G V x (eAxis a) (eAxis b)) (eAxis d)
  have hsklow : (B x).transpose = -B x := by
    ext i j
    change dOne (writtenKillingOne G V) x j i = -dOne (writtenKillingOne G V) x i j
    unfold dOne
    ring
  have hsk : (raiseTwo G B x).transpose = -raiseTwo G B x := by
    rw [raiseTwo_matrix_product,Matrix.transpose_mul,Matrix.transpose_mul,
      Matrix.transpose_transpose,hsklow]
    noncomm_ring
  have hsk' (a b : Ix4) : raiseTwo G B x a b = -raiseTwo G B x b a :=
    congrArg (fun P : Matrix Ix4 Ix4 ℝ => P b a) hsk
  change chartVectorDivergence G (trueTwoColumn (raiseTwo G B) c) x =
    2 * ∑ d : Ix4, q c d * inversePairTrace q (fun a b => H a b d)
  rw [← chartUpperTwoTrace_divergence G (raiseTwo G B) x c h.torsion hsk']
  have hl (a : Ix4) : chartLowerTwoNabla G B x a = Matrix.of (fun b d : Ix4 => 2 * H a b d) := by
    ext b d
    exact chartLowerKillingNabla_reads_actual_hessian G V x h hV hNear hK a b d
  simp_rw [actualCovariantDerivative_raiseTwo G B x _ h hG hB hQ hInv,hl]
  exact raise_contract_actual_lower q H c

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.chartUpperTwoTrace_divergence
#print axioms EMClassification.Tod4.chartLowerKillingNabla_reads_actual_hessian
#print axioms EMClassification.Tod4.originalKomarRaisedDivergence_reads_hessian