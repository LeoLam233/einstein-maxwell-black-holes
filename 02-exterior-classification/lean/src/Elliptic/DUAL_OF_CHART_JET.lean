import TOD4_ACTUAL_DUAL_JETS_R5

/-! The Hodge differentiability used by the genuine dt_0: it needs
only a coefficient jet of the actual unstarred field, not an ambient
global smoothness extension of that field. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Manifold Topology BigOperators ContDiff
noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]

theorem fixedSignHodge_of_actualJet (g F : MetricField M) (hg : SmoothTwoTensor g)
    (hLor : LorentzSignature g)
    (p : M) (x : SpaceTimeModel) (hx : x ∈ (extChartAt STModel p).target) (s : ℝ)
    (hFk : MetricJetAt (coordTensor F p) x) :
    MetricJetAt (fun y i j => s*hodgeTwo (coordTensor g p) (coordTensor F p) y i j) x := by
  let U := (extChartAt STModel p).target
  let G := coordTensor g p
  let B := coordTensor F p
  have hN := (isOpen_extChartAt_target p).mem_nhds hx
  have hD := actualMatrix_det_contDiffOn U G (actualWrittenMetric_coefficient_contDiffOn g hg p)
  have hdet : (G x).det < 0 := actualWritten_lorentz_det_negative g hLor p hx
  have hd0 : DifferentiableAt ℝ (fun y => (G y).det) x :=
    (hD.contDiffAt hN).differentiableAt (by simp)
  have hs : DifferentiableAt ℝ (fun y => Real.sqrt (-(G y).det)) x :=
    hd0.neg.sqrt (neg_ne_zero.mpr hdet.ne)
  have hR : DifferentiableAt ℝ (fun y => Real.sqrt (-(G y).det) / 2) x := by
    simpa only [div_eq_mul_inv,mul_comm] using hs.const_mul ((2:ℝ)⁻¹)
  have hI (i j : Ix4) : DifferentiableAt ℝ (fun y => ((G y)⁻¹) i j) x := by
    have h := actualMatrix_inverse_coefficient_contDiffOn U G
      (actualWrittenMetric_coefficient_contDiffOn g hg p)
      (fun z hz => (actualWritten_lorentz_det_negative g hLor p hz).ne) i j
    exact (h.contDiffAt hN).differentiableAt (by simp)
  have hB : MetricJetAt B x := hFk
  have hA (a b : Ix4) : DifferentiableAt ℝ (fun z => raiseTwo G B z a b) x := by
    unfold raiseTwo
    apply DifferentiableAt.fun_sum
    intro c _
    apply DifferentiableAt.fun_sum
    intro d _
    exact ((hI a c).mul (hI b d)).mul (hB c d)
  intro i j
  change DifferentiableAt ℝ (fun y => s*hodgeTwo G B y i j) x
  unfold hodgeTwo
  apply DifferentiableAt.const_mul
  apply hR.mul
  apply DifferentiableAt.fun_sum
  intro a _
  apply DifferentiableAt.fun_sum
  intro b _
  exact (hA a b).const_mul _

theorem actualOrientedDual_of_actualJet {D : Set M} (hD : IsOpen D) (o : ActualOrientationOn D)
    (g F : MetricField M) (hg : SmoothTwoTensor g)
    (hLor : LorentzSignature g) (p : M) (x : SpaceTimeModel)
    (hx : x ∈ (extChartAt STModel p).target) (hd : (extChartAt STModel p).symm x ∈ D)
    (hFk : MetricJetAt (coordTensor F p) x) :
    MetricJetAt (coordTensor (actualOrientedDual o g F) p) x := by
  let e := extChartAt STModel p
  let U := e.target ∩ e.symm ⁻¹' D
  have hU : IsOpen U :=
    (continuousOn_extChartAt_symm p).isOpen_inter_preimage (isOpen_extChartAt_target p) hD
  have hN := hU.mem_nhds (show x ∈ U from ⟨hx,hd⟩)
  have h' (z : SpaceTimeModel) (hz : z ∈ U) (i j : Ix4) :
      coordTensor (actualOrientedDual o g F) p z i j =
        o.sign p z * hodgeTwo (coordTensor g p) (coordTensor F p) z i j := by
    -- Use the chart formula with the prescribed sheet, not a separately chosen orientation.
    exact actualOrientedDual_chart_receipt o g F hLor p z hz.1 hz.2 i j
  intro i j
  have he : (fun z => coordTensor (actualOrientedDual o g F) p z i j) =ᶠ[𝓝 x]
      fun z => o.sign p x * hodgeTwo (coordTensor g p) (coordTensor F p) z i j := by
    filter_upwards [hN,orientationSign_germ hD o p x hx hd] with z hz hs
    change o.sign p z = o.sign p x at hs
    rw [h' z hz i j,hs]
  exact (fixedSignHodge_of_actualJet g F hg hLor p x hx (o.sign p x) hFk i j).congr_of_eventuallyEq he

end
end EMClassification.Tod4


#print axioms EMClassification.Tod4.fixedSignHodge_of_actualJet
#print axioms EMClassification.Tod4.actualOrientedDual_of_actualJet