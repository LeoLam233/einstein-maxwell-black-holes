import TOD4_KOMAR_DENSITY_DIVERGENCE_R3
import TOD4_KOMAR_CONTRACTED_RAISE_R3
import TOD4_ORIGINAL_KILLING_COVECTOR
import TOD4_ACTUAL_DUAL_JETS_R5

/-! The actual original Komar source in the same physical chart.
The unique inverse, original stationary generator, true Ricci and
signed volume all refer to the same metric and exterior. -/
namespace EMClassification.Tod4
open Set Filter
open scoped Manifold Topology ContDiff BigOperators
noncomputable section
set_option maxRecDepth 4100
set_option maxHeartbeats 1300000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem actualOriginalKillingTwo_metricJet
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (x : SpaceTimeModel)
    (hx : x ∈ (extChartAt STModel p).target) :
    MetricJetAt (writtenKillingTwo (coordTensor H.g p) (writtenGenerator H.flow p)) x := by
  let G := coordTensor H.g p
  let V := writtenGenerator H.flow p
  have h : MetricConnectionAt G x := actualMetricConnectionAt H.g H.g_smooth H.lorentz p x hx
  have hRoot := H.norm_original_true_written_killing p hx
  have hV₂ : ContDiffAt ℝ 2 V x := hRoot.1
  have hK : normKillingNear G V x := hRoot.2
  have hV : ContDiffAt ℝ (1+1) V x := by rw [one_add_one_eq_two]; exact hV₂
  have hNear : ∀ᶠ y in 𝓝 x, MetricConnectionAt G y ∧ DifferentiableAt ℝ V y := by
    filter_upwards [(isOpen_extChartAt_target p).mem_nhds hx] with y hy
    have hY : ContDiffAt ℝ 2 V y := (H.norm_original_true_written_killing p hy).1
    exact ⟨actualMetricConnectionAt H.g H.g_smooth H.lorentz p y hy,
      hY.differentiableAt (by decide)⟩
  intro a b
  have hgerm : (fun y => writtenKillingTwo G V y a b) =ᶠ[𝓝 x]
    fun y => 2 * chartB G y (normChartNabla G V y (eAxis a)) (eAxis b) := by
    filter_upwards [hNear,hK] with y hy hk
    exact writtenKillingTwo_eq_twoNabla_point G V y hy.1 hy.2 hk a b
  have hA : DifferentiableAt ℝ (fun y => normChartNabla G V y (eAxis a)) x :=
    norm_chart_nabla_regular h hV (eAxis a)
  have hP : DifferentiableAt ℝ (fun y => chartB G y (normChartNabla G V y (eAxis a)) (eAxis b)) x :=
    ((h.B.differentiableAt (by decide)).clm_apply hA).clm_apply (differentiableAt_const (eAxis b))
  exact (hP.const_mul 2).congr_of_eventuallyEq hgerm

theorem writtenKillingTwo_raised_skew (G : Cov2) (V : SpaceTimeModel → SpaceTimeModel)
    (x : SpaceTimeModel) (a b : Ix4) :
    raiseTwo G (writtenKillingTwo G V) x a b = -raiseTwo G (writtenKillingTwo G V) x b a := by
  let B := writtenKillingTwo G V
  have hB : (B x).transpose = -B x := by
    ext i j
    change dOne (writtenKillingOne G V) x j i = -dOne (writtenKillingOne G V) x i j
    unfold dOne
    ring
  have h' : (raiseTwo G B x).transpose = -raiseTwo G B x := by
    rw [raiseTwo_matrix_product,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,
      hB]
    noncomm_ring
  exact congrArg (fun P : Matrix Ix4 Ix4 ℝ => P b a) h'

theorem actualOriginalKomar_unsigned_chart
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (x : SpaceTimeModel)
    (hx : x ∈ (extChartAt STModel p).target) (i j k : Ix4) :
    let G := coordTensor H.g p
    let V := writtenGenerator H.flow p
    exteriorDerivative (hodgeTwo G (writtenKillingTwo G V)) x i j k =
      2 * komarStarRicci G V x i j k := by
  let G := coordTensor H.g p
  let V := writtenGenerator H.flow p
  let B := writtenKillingTwo G V
  let U := (extChartAt STModel p).target
  have h : MetricConnectionAt G x := actualMetricConnectionAt H.g H.g_smooth H.lorentz p x hx
  have hRoot := H.norm_original_true_written_killing p hx
  have hV₂ : ContDiffAt ℝ 2 V x := hRoot.1
  have hK : normKillingNear G V x := hRoot.2
  have hV : ContDiffAt ℝ (1+1) V x := by rw [one_add_one_eq_two]; exact hV₂
  have hG : MetricJetAt G x := actualMetricJetAt H.g H.g_smooth p x hx
  have hB : MetricJetAt B x := actualOriginalKillingTwo_metricJet H p x hx
  have hNeg : ∀ᶠ y in 𝓝 x,(G y).det < 0 := by
    filter_upwards [(isOpen_extChartAt_target p).mem_nhds hx] with y hy
    exact actualWritten_lorentz_det_negative H.g H.lorentz p hy
  have hInv : ∀ᶠ y in 𝓝 x, IsUnit (G y).det := hNeg.mono
    (fun _ hy => isUnit_iff_ne_zero.mpr hy.ne)
  have hQ : MetricJetAt (fun y => (G y)⁻¹) x := by
    intro a b
    have hD := actualMatrix_inverse_coefficient_contDiffOn U G
      (actualWrittenMetric_coefficient_contDiffOn H.g H.g_smooth p)
      (fun z hz => (actualWritten_lorentz_det_negative H.g H.lorentz p hz).ne) a b
    exact (hD.contDiffAt ((isOpen_extChartAt_target p).mem_nhds hx)).differentiableAt (by simp)
  have hRg : MetricJetAt (raiseTwo G B) x := by
    rw [show raiseTwo G B = (fun y => (((G y)⁻¹ * B y) * ((G y)⁻¹).transpose)) from
      funext (raiseTwo_matrix_product G B)]
    exact actualChartMatrixJet_mul _ _ x
      (actualChartMatrixJet_mul _ _ x hQ hB) (fun a b => hQ b a)
  have hSym : (G x).transpose = G x := by
    ext a b
    rw [Matrix.transpose_apply,← chartB_axes G x b a,← chartB_axes G x a b]
    exact h.symm (eAxis b) (eAxis a)
  have hNear : ∀ᶠ y in 𝓝 x, MetricConnectionAt G y ∧ DifferentiableAt ℝ V y := by
    filter_upwards [(isOpen_extChartAt_target p).mem_nhds hx] with y hy
    have hY : ContDiffAt ℝ 2 V y := (H.norm_original_true_written_killing p hy).1
    exact ⟨actualMetricConnectionAt H.g H.g_smooth H.lorentz p y hy,
      hY.differentiableAt (by decide)⟩
  have hDiv (a : Ix4) :
      chartVectorDivergence G (raisedColumn G B a) x =
        -2 * ∑ b : Ix4, ((G x)⁻¹) a b * (∑ d : Ix4, V x d * ricci G x d b) := by
    change chartVectorDivergence G (trueTwoColumn (raiseTwo G B) a) x = _
    rw [originalKomarRaisedDivergence_reads_hessian G V x h hV hNear hK hG hB hQ hInv a]
    have hH (b : Ix4) : inversePairTrace ((G x)⁻¹)
        (fun a d => chartB G x (normChartNablaTwo G V x (eAxis a) (eAxis d)) (eAxis b)) =
        -(∑ d : Ix4, V x d * ricci G x d b) :=
      actualKillingHessian_reads_neg_physicalRicci G V x h hV hK
        (hNear.mono (fun _ hy => hy.1.torsion)) hInv.self_of_nhds b
    simp only [hH,mul_neg,Finset.sum_neg_distrib,mul_neg,neg_mul]
  change exteriorDerivative (hodgeTwo G B) x i j k = _
  exact komar_dstar_from_sameRicci G B V x i j k hG hSym hNeg.self_of_nhds hNeg hRg
    (Eventually.of_forall (fun z a b => writtenKillingTwo_raised_skew G V z a b)) hDiv


end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualOriginalKillingTwo_metricJet
#print axioms EMClassification.Tod4.writtenKillingTwo_raised_skew
#print axioms EMClassification.Tod4.actualOriginalKomar_unsigned_chart