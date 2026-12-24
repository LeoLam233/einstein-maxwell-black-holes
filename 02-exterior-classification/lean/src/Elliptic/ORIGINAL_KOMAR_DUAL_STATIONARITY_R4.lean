import TOD4_ORIGINAL_KOMAR_SIGNED_R3
import TOD4_ORIGINAL_KILLING_COVECTOR_FLOW_R4
import TOD4_ORIGINAL_DUAL_STATIONARITY_R6
import TOD4_DUAL_OF_CHART_JET

/-! The original signed *d(T♭) is invariant under the original
stationary flow. The smooth pullback of the one form, real chart
d-naturality, and signed Hodge covariance share the same derivative. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Manifold Topology BigOperators ContDiff
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem actualExteriorOne_eval_written_any (A : ActualCovector M)
    (p : M) (z U V : SpaceTimeModel) (hz : z ∈ (extChartAt STModel p).target)
    (hA : ∀ y : M, DifferentiableAt ℝ (actualCovectorChart A y) (extChartAt STModel y y)) :
    chartB (coordTensor (actualExteriorOne A) p) z U V =
      exteriorOneAt (actualCovectorChart A p) z U V := by
  let e := extChartAt STModel p
  let y := e.symm z
  have hp : y ∈ e.source := e.map_target hz
  have he : e y = z := e.right_inv hz
  have hq : y ∈ (extChartAt STModel y).source := mem_extChartAt_source y
  have h := actualExteriorOne_recharts A hp hq (hA y) U V
  have hJ (w : SpaceTimeModel) :
      actualTransitionJacobian p y y w =
        mfderiv STModel STModel (extChartAt STModel y) y (mfderiv STModel STModel e.symm z w) := by
    have h := actualTransitionJacobian_eval hp hq w
    change _ = mfderiv STModel STModel (extChartAt STModel y) y
      (mfderiv STModel STModel e.symm (e y) w) at h
    rwa [he] at h
  rw [he,hJ,hJ] at h
  rw [chartB_physical]
  change actualExteriorOne A y (mfderiv STModel STModel e.symm z U)
    (mfderiv STModel STModel e.symm z V) = _
  rw [actualExteriorOne_eval]
  exact h.symm

theorem actualOriginalKillingTwo_readBilinear
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (z U V : SpaceTimeModel)
    (hz : z ∈ (extChartAt STModel p).target) :
    chartB (coordTensor (actualExteriorOne (fun y => H.g y (H.T y))) p) z U V =
      exteriorOneAt (physicalOneCoord H.g H.T p) z U V := by
  let A : ActualCovector M := fun y => H.g y (H.T y)
  have h0 (y : M) : DifferentiableAt ℝ (actualCovectorChart A y) (extChartAt STModel y y) :=
    actualPhysicalOneCoord_differentiable H H.g H.g_smooth y _
      ((extChartAt STModel y).map_source (mem_extChartAt_source y))
  exact actualExteriorOne_eval_written_any A p z U V hz h0

theorem actualDual_inherits_local_matrix_pull
    (H : ClassificationInput (M:=M) (S:=S)) (o : ActualOrientationOn H.outside)
    (F : MetricField M) (p : M) (x : SpaceTimeModel) (hx : x ∈ (extChartAt STModel p).target)
    (hD : (extChartAt STModel p).symm x ∈ H.outside)
    (hF : ∀ᶠ t : ℝ in 𝓝 0,
      let G := chartWrittenFlow H.flow p
      let J := fluxTransferMatrix (fderiv ℝ (fun y : SpaceTimeModel => G (t,y)) x)
      coordTensor F p x = J.transpose*coordTensor F p (G (t,x))*J) (i j : Ix4) :
    let B := coordTensor (actualOrientedDual o H.g F) p
    (fun t : ℝ =>
      let G := chartWrittenFlow H.flow p
      let L := fderiv ℝ (fun y : SpaceTimeModel => G (t,y)) x
      chartB B (G (t,x)) (L (eAxis i)) (L (eAxis j))) =ᶠ[𝓝 (0:ℝ)]
        fun _ => chartB B x (eAxis i) (eAxis j) := by
  let e := extChartAt STModel p
  let G := chartWrittenFlow H.flow p
  let z := e.symm x
  let q : ℝ → SpaceTimeModel := fun t => G (t,x)
  let B := coordTensor (actualOrientedDual o H.g F) p
  have hφ : ContinuousAt (fun t : ℝ => H.flow.eval t z) 0 :=
    (H.flow_smooth.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
  have hQ : H.flow.eval 0 z ∈ e.source := by rw [H.flow.zero]; exact e.map_target hx
  have hq0 : q 0 = x := by
    change e (H.flow.eval 0 z) = x
    rw [H.flow.zero]
    exact e.right_inv hx
  have hq : Tendsto q (𝓝 0) (𝓝 x) := by
    have h : ContinuousAt q 0 := (writtenTime_hasDerivAt_actualT H p x hx).continuousAt
    exact hq0 ▸ h
  have hS := (orientationSign_germ H.actualOutside_isOpen o p x hx hD).comp_tendsto hq
  filter_upwards [hφ.eventually ((isOpen_extChartAt_source p).mem_nhds hQ),hS,
    actualFlowSpatial_det_pos_germ H p x hx,hF] with t ht hs hdet hFt
  let L := fderiv ℝ (fun y : SpaceTimeModel => G (t,y)) x
  let J := fluxTransferMatrix L
  have hqt : q t ∈ e.target := e.map_source ht
  have htd : e.symm (q t) ∈ H.outside := by
    change e.symm (e (H.flow.eval t z)) ∈ H.outside
    rw [e.left_inv ht]
    exact H.outside_stationary t hD
  have hMet : coordTensor H.g p x = J.transpose * coordTensor H.g p (q t) * J := by
    ext a b
    rw [fluxTransferMatrix_pair,← chartB_axes (coordTensor H.g p) x a b]
    exact (actualWrittenTensor_pullback H.flow H.g H.metric_stationary p t x
      (eAxis a) (eAxis b) hx ht).symm
  have ha := o.sign_unit p x hx hD
  have hb := o.sign_unit p (q t) hqt htd
  change o.sign p (q t) = o.sign p x at hs
  have hP : 0 < o.sign p x * o.sign p (q t) * J.det := by
    rw [hs]
    rcases ha with h | h <;> simpa [h] using hdet
  have hW (y : SpaceTimeModel) (hy : y ∈ e.target) (hdy : e.symm y ∈ H.outside) :
      B y = physicalPointDual (coordTensor H.g p y) (coordTensor F p y) (o.sign p y) := by
    ext a b
    rw [physicalPointDual_eq_coord]
    exact actualOrientedDual_chart_receipt o H.g F H.lorentz p y hy hdy a b
  have h' := physicalPointDual_covariant _ _ _ _ J _ _ ha hb
    (actualWritten_lorentz_det_negative H.g H.lorentz p hqt)
    (actualWritten_lorentz_det_negative H.g H.lorentz p hx) hMet hFt hP
  have hR : B x = J.transpose * B (q t) * J := by rwa [← hW x hx hD,← hW _ hqt htd] at h'
  have hi := congrArg (fun P : FourMatrix => P i j) hR
  rw [fluxTransferMatrix_pair,← chartB_axes B x i j] at hi
  exact hi.symm

theorem actualOriginalKomarDual_lie_zero
    (H : ClassificationInput (M:=M) (S:=S)) (o : ActualOrientationOn H.outside)
    (p : M) (x : SpaceTimeModel) (hx : x ∈ (extChartAt STModel p).target)
    (hD : (extChartAt STModel p).symm x ∈ H.outside) (i j : Ix4) :
    let K := actualExteriorOne (fun y => H.g y (H.T y))
    lieTwo (fun z a => writtenGenerator H.flow p z a)
      (coordTensor (actualOrientedDual o H.g K) p) x i j = 0 := by
  let e := extChartAt STModel p
  let K := actualExteriorOne (fun y => H.g y (H.T y))
  let B := coordTensor (actualOrientedDual o H.g K) p
  let W := writtenKillingTwo (coordTensor H.g p) (writtenGenerator H.flow p)
  have hW : MetricJetAt W x := actualOriginalKillingTwo_metricJet H p x hx
  have hK : MetricJetAt (coordTensor K p) x := by
    intro u v
    have hk : (fun y => coordTensor K p y u v) =ᶠ[𝓝 x] fun y => W y u v := by
      filter_upwards [(isOpen_extChartAt_target p).mem_nhds hx] with y hy
      exact actualKillingTwo_is_exteriorOne H p y hy u v
    exact (hW u v).congr_of_eventuallyEq hk
  have hB : MetricJetAt B x :=
    actualOrientedDual_of_actualJet H.actualOutside_isOpen o H.g K H.g_smooth H.lorentz p x hx hD hK
  have hφ : ContinuousAt (fun t : ℝ => H.flow.eval t (e.symm x)) 0 :=
    (H.flow_smooth.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
  have hQ : H.flow.eval 0 (e.symm x) ∈ e.source := by rw [H.flow.zero]; exact e.map_target hx
  have hPull : ∀ᶠ t : ℝ in 𝓝 0,
      let P := chartWrittenFlow H.flow p
      let J := fluxTransferMatrix (fderiv ℝ (fun y : SpaceTimeModel => P (t,y)) x)
      coordTensor K p x = J.transpose*coordTensor K p (P (t,x))*J := by
    filter_upwards [hφ.eventually ((isOpen_extChartAt_source p).mem_nhds hQ)] with t ht
    let P := fun z : SpaceTimeModel => chartWrittenFlow H.flow p (t,z)
    let J := fluxTransferMatrix (fderiv ℝ P x)
    have hP : P x ∈ e.target := e.map_source ht
    change coordTensor K p x = J.transpose*coordTensor K p (P x)*J
    ext a b
    rw [fluxTransferMatrix_pair,← chartB_axes (coordTensor K p) x a b,
      actualOriginalKillingTwo_readBilinear H p x (eAxis a) (eAxis b) hx,
      actualOriginalKillingTwo_readBilinear H p (P x) (fderiv ℝ P x (eAxis a)) (fderiv ℝ P x (eAxis b)) hP]
    exact (originalKillingTwo_stationary_written_axes H p t x hx ht a b).symm
  exact actualWrittenLie_of_localPullback H B p x hx hB
    (actualDual_inherits_local_matrix_pull H o K p x hx hD hPull) i j

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualExteriorOne_eval_written_any
#print axioms EMClassification.Tod4.actualDual_inherits_local_matrix_pull
#print axioms EMClassification.Tod4.actualOriginalKomarDual_lie_zero
