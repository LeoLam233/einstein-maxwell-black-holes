import TOD4_KILLING_HESSIAN_TRACE
import TOD2_NORM_KILLING_TRANSPORT_R2
import TOD2_NORM_CURVATURE_RICCI_LINK_R2

/-! Actual Komar contraction on the same displayed metric, vector
generator and connection. The output is the true coordinate curvature
trace, available to the physical Ricci readback from the AF seat. -/
namespace EMClassification.Tod4
open Set Filter
open scoped ContDiff Topology BigOperators
noncomputable section

theorem inversePairTrace_actual_metric_read
    (G : Cov2) (x : SpaceTimeModel) (U : Ix4 → SpaceTimeModel)
    (hG : ∀ i j, G x i j = G x j i) (hInv : IsUnit (G x).det) :
    inversePairTrace ((G x)⁻¹) (fun a b => chartB G x (U a) (eAxis b)) =
      ∑ a : Ix4, U a a := by
  let g := G x
  have hrow (a b : Ix4) : chartB G x (U a) (eAxis b) =
      ∑ c : Ix4, U a c * g b c := by
    calc
      _ = chartB G x (∑ c, U a c • eAxis c) (eAxis b) :=
        congrArg (fun v => chartB G x v (eAxis b)) (sum_smul_eAxis (U a)).symm
      _ = _ := by
        simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,chartB_axes]
        apply Finset.sum_congr rfl
        intro c _
        rw [hG c b]
  have hprod : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul _ hInv
  unfold inversePairTrace
  apply Finset.sum_congr rfl
  intro a _
  simp only [hrow,Finset.mul_sum]
  calc
    _ = ∑ c : Ix4, ∑ b : Ix4, g⁻¹ a b * (U a c * g b c) := Finset.sum_comm
    _ = ∑ c : Ix4, U a c * (g⁻¹ * g) a c := by
      simp only [Matrix.mul_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = _ := by
      rw [hprod]
      simp [Matrix.one_apply, mul_ite]

theorem actualKillingHessian_reads_neg_curvatureTrace
    (G : Cov2) (V : SpaceTimeModel → SpaceTimeModel) (x : SpaceTimeModel)
    (h : MetricConnectionAt G x) (hreg : ContDiffAt ℝ (1+1) V x)
    (hkill : normKillingNear G V x)
    (hinv : IsUnit (G x).det) (c : Ix4) :
    inversePairTrace ((G x)⁻¹)
      (fun a b => chartB G x (normChartNablaTwo G V x (eAxis a) (eAxis b)) (eAxis c)) =
      -(∑ a : Ix4, normChartCurvature G x (eAxis a) (eAxis c) (V x) a) := by
  let H := fun a b c : Ix4 =>
    chartB G x (normChartNablaTwo G V x (eAxis a) (eAxis b)) (eAxis c)
  let R := fun a b c : Ix4 =>
    chartB G x (normChartCurvature G x (eAxis a) (eAxis b) (V x)) (eAxis c)
  have hg (a b : Ix4) : G x a b = G x b a := by
    simpa only [chartB_axes] using h.symm (eAxis a) (eAxis b)
  have ht : (G x).transpose = G x := by
    ext a b
    exact hg b a
  have hti : ((G x)⁻¹).transpose = (G x)⁻¹ := by rw [Matrix.transpose_nonsing_inv, ht]
  have hgi (a b : Ix4) : ((G x)⁻¹) a b = ((G x)⁻¹) b a :=
    (congrArg (fun Q : Matrix Ix4 Ix4 ℝ => Q a b) hti).symm
  have hk (a b d : Ix4) : H a b d = -H a d b := by
    have hK := norm_actual_killing_hessian_skew h hreg hkill (eAxis a) (eAxis b) (eAxis d)
    rw [h.symm (eAxis b) (normChartNablaTwo G V x (eAxis a) (eAxis d))] at hK
    change H a b d + H a d b = 0 at hK
    linarith only [hK]
  have hr (a b d : Ix4) : H a b d - H b a d = R a b d := by
    have hc := norm_actual_ricci_commutator h hreg (eAxis a) (eAxis b)
    have he := congrArg (fun q => chartB G x q (eAxis d)) hc
    simpa only [H,R,map_sub,sub_apply] using he
  change inversePairTrace ((G x)⁻¹) (fun a b => H a b c) = _
  rw [killingHessian_trace_eq_neg_curvature ((G x)⁻¹) H R c hgi hk hr]
  rw [inversePairTrace_actual_metric_read G x
      (fun a => normChartCurvature G x (eAxis a) (eAxis c) (V x)) hg hinv]

theorem trueCurvatureTrace_reads_ricciWithVector
    (G : Cov2) (x u : SpaceTimeModel) (c : Ix4)
    (hG : DifferentiableAt ℝ (chartGamma G) x)
    (ht : ∀ᶠ y in 𝓝 x, ∀ v w, chartGamma G y v w = chartGamma G y w v) :
    (∑ a : Ix4, normChartCurvature G x (eAxis a) (eAxis c) u a) =
    ∑ i : Ix4, u i * ricci G x i c := by
  let L (a : Ix4) : SpaceTimeModel →L[ℝ] SpaceTimeModel :=
    fderiv ℝ (chartGamma G) x (eAxis a) (eAxis c) -
    fderiv ℝ (chartGamma G) x (eAxis c) (eAxis a) +
    (chartGamma G x (eAxis a)).comp (chartGamma G x (eAxis c)) -
    (chartGamma G x (eAxis c)).comp (chartGamma G x (eAxis a))
  have hL (a : Ix4) (w : SpaceTimeModel) :
      L a w = normChartCurvature G x (eAxis a) (eAxis c) w := by
    simp only [L,normChartCurvature,sub_apply,add_apply,ContinuousLinearMap.comp_apply]
  have hsum (a : Ix4) :
      normChartCurvature G x (eAxis a) (eAxis c) u a =
        ∑ i : Ix4, u i * normChartCurvature G x (eAxis a) (eAxis c) (eAxis i) a := by
    let P := (axisRead a).comp (L a)
    have hP (w : SpaceTimeModel) : P w =
        normChartCurvature G x (eAxis a) (eAxis c) w a :=
      congrArg (fun z : SpaceTimeModel => z a) (hL a w)
    calc
      _ = P u := (hP u).symm
      _ = P (∑ i : Ix4, u i • eAxis i) := congrArg P (sum_smul_eAxis u).symm
      _ = (∑ i : Ix4, u i * P (eAxis i)) := by
        simp only [map_sum,map_smul,smul_eq_mul]
      _ = _ := Finset.sum_congr rfl (fun i _ => congrArg (fun v => u i * v) (hP (eAxis i)))
  simp only [hsum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum, norm_actual_killing_curvature_reads_physical_ricci G x hG ht i c]

theorem actualKillingHessian_reads_neg_physicalRicci
    (G : Cov2) (V : SpaceTimeModel → SpaceTimeModel) (x : SpaceTimeModel)
    (h : MetricConnectionAt G x) (hreg : ContDiffAt ℝ (1+1) V x)
    (hkill : normKillingNear G V x)
    (ht : ∀ᶠ y in 𝓝 x, ∀ v w, chartGamma G y v w = chartGamma G y w v)
    (hinv : IsUnit (G x).det) (c : Ix4) :
    inversePairTrace ((G x)⁻¹)
      (fun a b => chartB G x (normChartNablaTwo G V x (eAxis a) (eAxis b)) (eAxis c)) =
      -(∑ i : Ix4, V x i * ricci G x i c) := by
  rw [actualKillingHessian_reads_neg_curvatureTrace G V x h hreg hkill hinv c,
    trueCurvatureTrace_reads_ricciWithVector G x (V x) c h.Γ ht]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.inversePairTrace_actual_metric_read
#print axioms EMClassification.Tod4.actualKillingHessian_reads_neg_curvatureTrace

#print axioms EMClassification.Tod4.trueCurvatureTrace_reads_ricciWithVector
#print axioms EMClassification.Tod4.actualKillingHessian_reads_neg_physicalRicci