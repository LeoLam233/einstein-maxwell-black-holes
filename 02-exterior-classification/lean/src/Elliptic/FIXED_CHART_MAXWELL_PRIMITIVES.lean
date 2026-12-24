import TOD4_FIXED_CHART_STATIONARY_HODGE_R2
import TOD4_GLOBAL_ACTUAL_MAGNETIC_R9

/-! The two local §2 Faraday potentials follow from the original
Maxwell equations in any fixed signed actual chart. Their germs
are available before the DOC's global orientation and topology. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Manifold Topology BigOperators
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem fixedWrittenFaraday_dual_closed
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (x : SpaceTimeModel)
    (hx : x ∈ (extChartAt STModel p).target) (s : ℝ) (hs : s=1 ∨ s = -1)
    (i j k : Ix4) :
    exteriorDerivative (writtenFixedHodge (coordTensor H.g p) (coordTensor H.F p) s)
      x i j k = 0 := by
  have h := (H.equations p x hx).2.2 i j k
  rcases hs with rfl | rfl
  · have he (G B : Cov2) : writtenFixedHodge G B 1 = hodgeTwo G B := by
      funext z i j
      exact one_mul _
    rwa [he]
  · simp only [writtenFixedHodge,neg_mul,one_mul,exteriorDerivative,chartPartial,
      fderiv_fun_neg,neg_apply] at h ⊢
    linarith only [h]

theorem actualStationaryTensor_localMatrixPull
    (H : ClassificationInput (M:=M) (S:=S)) (F : MetricField M) (hF : StationaryTensor H.flow F)
    (p : M) (x : SpaceTimeModel) (hx : x ∈ (extChartAt STModel p).target) :
    ∀ᶠ t : ℝ in 𝓝 0,
      let G := chartWrittenFlow H.flow p
      let J := fluxTransferMatrix (fderiv ℝ (fun y : SpaceTimeModel => G (t,y)) x)
      coordTensor F p x = J.transpose*coordTensor F p (G (t,x))*J := by
  let e := extChartAt STModel p
  let z := e.symm x
  have hφ : ContinuousAt (fun t : ℝ => H.flow.eval t z) 0 :=
    (H.flow_smooth.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
  have hQ : H.flow.eval 0 z ∈ e.source := by rw [H.flow.zero]; exact e.map_target hx
  filter_upwards [hφ.eventually ((isOpen_extChartAt_source p).mem_nhds hQ)] with t ht
  ext a b
  rw [fluxTransferMatrix_pair,←chartB_axes (coordTensor F p) x a b]
  exact (actualWrittenTensor_pullback H.flow F hF p t x (eAxis a) (eAxis b) hx ht).symm

theorem fixedWrittenFaraday_dual_contraction_closed
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (x : SpaceTimeModel)
    (hx : x ∈ (extChartAt STModel p).target) (s : ℝ) (hs : s=1 ∨ s = -1)
    (i j : Ix4) :
    let X := fun y a => writtenGenerator H.flow p y a
    dOne (contractTwo X (writtenFixedHodge (coordTensor H.g p) (coordTensor H.F p) s)) x i j = 0 := by
  let X := fun y a => writtenGenerator H.flow p y a
  let g := coordTensor H.g p
  let F := coordTensor H.F p
  let G := writtenFixedHodge g F s
  have hF := actualMetricJetAt H.F H.F_smooth p x hx
  have hG := writtenFixedHodge_metricJet H.g F H.g_smooth H.lorentz p x hx s hF
  have hX (i : Ix4) : DifferentiableAt ℝ (fun y => X y i) x :=
    (axisRead i).differentiableAt.comp x ((H.norm_original_true_written_killing p hx).1.differentiableAt (by decide))
  have hLie := writtenFixedHodge_inherits_lie_zero H F p x hx s hs hF
    (actualStationaryTensor_localMatrixPull H H.F H.field_stationary p x hx) i j
  have hD (k : Ix4) : exteriorDerivative G x k i j = 0 :=
    fixedWrittenFaraday_dual_closed H p x hx s hs k i j
  change dOne (contractTwo X G) x i j=0
  rw [cartanTwo X G x i j hX hG (writtenFixedHodge_skew g F s),hLie]
  simp only [hD,mul_zero,Finset.sum_const_zero,sub_zero]

theorem fixedWrittenFaraday_bothPrimitives
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (x : SpaceTimeModel)
    (hx : x ∈ (extChartAt STModel p).target) (s : ℝ) (hs : s=1 ∨ s = -1) :
    let V := writtenGenerator H.flow p
    let F := coordTensor H.F p
    let G := writtenFixedHodge (coordTensor H.g p) F s
    ∃ r > 0, Metric.ball x r ⊆ (extChartAt STModel p).target ∧
      ∃ a b : SpaceTimeModel → ℝ, ∀ y ∈ Metric.ball x r,
        HasFDerivAt a (chartB F y (V y)) y ∧ HasFDerivAt b (chartB G y (V y)) y := by
  let V := writtenGenerator H.flow p
  let F := coordTensor H.F p
  let G := writtenFixedHodge (coordTensor H.g p) F s
  let U := (extChartAt STModel p).target
  have hD (Q : Cov2) (hQ : ∀ y ∈ U, MetricJetAt Q y) :
      DifferentiableOn ℝ (fun y => chartB Q y (V y)) U := by
    intro y hy
    have dB := chartB_metricJet_differentiableAt Q y (hQ y hy)
    have dV := (H.norm_original_true_written_killing p hy).1.differentiableAt (by decide)
    exact (dB.clm_apply dV).differentiableWithinAt
  have hRead (Q : Cov2) (y : SpaceTimeModel) (i : Ix4) :
      chartB Q y (V y) (eAxis i) = contractTwo (fun z a => V z a) Q y i :=
    chartB_argRightAxis Q y (V y) i
  have hcurl (Q : Cov2) (hQ : ∀ y ∈ U, ∀ i j, dOne (contractTwo (fun z a => V z a) Q) y i j=0) :
      ∀ y ∈ U, ∀ i j : Ix4,
        chartPartial (fun z => chartB Q z (V z) (eAxis j)) y i =
          chartPartial (fun z => chartB Q z (V z) (eAxis i)) y j := by
    intro y hy i j
    rw [show (fun z => chartB Q z (V z) (eAxis j)) = _ from funext fun z => hRead Q z j,
      show (fun z => chartB Q z (V z) (eAxis i)) = _ from funext fun z => hRead Q z i]
    exact sub_eq_zero.mp (hQ y hy i j)
  have hF (y : SpaceTimeModel) (hy : y ∈ U) : MetricJetAt F y := actualMetricJetAt H.F H.F_smooth p y hy
  have hG (y : SpaceTimeModel) (hy : y ∈ U) : MetricJetAt G y :=
    writtenFixedHodge_metricJet H.g F H.g_smooth H.lorentz p y hy s (hF y hy)
  have hCF (y : SpaceTimeModel) (hy : y ∈ U) (i j : Ix4) :
      dOne (contractTwo (fun z a => V z a) F) y i j = 0 := by
    have hLie := (actualStationaryTensor_lieClosed H H.F H.field_stationary H.F_smooth p y hy).2
    have hX (i : Ix4) : DifferentiableAt ℝ (fun z => V z i) y :=
      (axisRead i).differentiableAt.comp y ((H.norm_original_true_written_killing p hy).1.differentiableAt (by decide))
    exact actualMaxwell_electricContractionClosed H.g H.F H.equations H.F_alt H.F_smooth p y hy _ hX hLie i j
  obtain ⟨r,hr,hR,a,ha⟩ := trueChartPoincare_near (fun y => chartB F y (V y)) U
    (isOpen_extChartAt_target p) (hD F hF) (hcurl F hCF) x hx
  obtain ⟨t,ht,hT,b,hb⟩ := trueChartPoincare_near (fun y => chartB G y (V y)) U
    (isOpen_extChartAt_target p) (hD G hG)
      (hcurl G fun y hy i j => fixedWrittenFaraday_dual_contraction_closed H p y hy s hs i j) x hx
  have h1 := Metric.ball_subset_ball (min_le_left r t) (x:=x)
  have h2 := Metric.ball_subset_ball (min_le_right r t) (x:=x)
  exact ⟨min r t,lt_min hr ht,h1.trans hR,a,b,fun y hy => ⟨ha y (h1 hy),hb y (h2 hy)⟩⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.fixedWrittenFaraday_dual_closed
#print axioms EMClassification.Tod4.actualStationaryTensor_localMatrixPull
#print axioms EMClassification.Tod4.fixedWrittenFaraday_dual_contraction_closed
#print axioms EMClassification.Tod4.fixedWrittenFaraday_bothPrimitives