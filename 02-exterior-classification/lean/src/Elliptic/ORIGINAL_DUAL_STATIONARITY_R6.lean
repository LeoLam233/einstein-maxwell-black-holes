import TOD4_ACTUAL_DUAL_JETS_R5
import TOD4_LOCAL_WRITTEN_LIE

/-! The original rational Hodge transform is invariant under the
actual physical stationary flow near zero in each exterior chart.
Positive determinant is obtained from the identity at zero, not
assumed for a second stationary transformation. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Manifold Topology BigOperators ContDiff
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem actualFlowSpatial_det_pos_germ
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (x : SpaceTimeModel)
    (hx : x ∈ (extChartAt STModel p).target) :
    ∀ᶠ t : ℝ in 𝓝 0, 0 <
      (fluxTransferMatrix (fderiv ℝ (fun y : SpaceTimeModel => chartWrittenFlow H.flow p (t,y)) x)).det := by
  let e := extChartAt STModel p
  let G := chartWrittenFlow H.flow p
  let A : ℝ → FourMatrix := fun t i j => fderiv ℝ G (t,x) (0,eAxis j) i
  have hG : ContDiffAt ℝ 2 G ((0:ℝ),x) := actualWrittenFlow_contDiffAt_two H p x hx
  have hC (i j : Ix4) : ContinuousAt (fun t => A t i j) 0 :=
    (axisRead i).continuous.continuousAt.comp
      (writtenFlowSpatialJacobian_hasDerivAt G x (eAxis j) hG).continuousAt
  have hd : ContinuousAt (fun t => (A t).det) 0 := by
    classical
    simp only [Matrix.det_apply']
    have hP (σ : Equiv.Perm Ix4) (D : Finset Ix4) :
        ContinuousAt (fun t : ℝ => ∏ i ∈ D, A t (σ i) i) 0 := by
      induction D using Finset.induction_on with
      | empty => simpa only [Finset.prod_empty] using continuousAt_const (y:=(1:ℝ))
      | @insert i D hi hD =>
        simp only [Finset.prod_insert hi]
        exact (hC (σ i) i).mul hD
    let v (σ : Equiv.Perm Ix4) (t : ℝ) : ℝ := ((σ.sign : ℤ) : ℝ) * ∏ i : Ix4, A t (σ i) i
    have hV (D : Finset (Equiv.Perm Ix4)) :
        ContinuousAt (fun t : ℝ => ∑ σ ∈ D, v σ t) 0 := by
      induction D using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using continuousAt_const (y:=(0:ℝ))
      | @insert σ D hσ ih =>
        simp only [Finset.sum_insert hσ]
        exact (continuousAt_const.mul (hP σ Finset.univ)).add ih
    exact hV Finset.univ
  have hq : (fun y : SpaceTimeModel => G (0,y)) =ᶠ[𝓝 x] id := by
    filter_upwards [(isOpen_extChartAt_target p).mem_nhds hx] with z hz
    change e (H.flow.eval 0 (e.symm z)) = z
    rw [H.flow.zero]
    exact e.right_inv hz
  have hA0 : A 0 = 1 := by
    ext i j
    change fderiv ℝ G (0,x) (0,eAxis j) i = _
    rw [← jointChartSpatialDifferential_eq_slice G 0 x (eAxis j) (hG.differentiableAt (by decide)),
      hq.fderiv_eq, fderiv_id, ContinuousLinearMap.id_apply]
    change (if i = j then 1 else 0) = _
    rw [Matrix.one_apply]
  obtain ⟨U,hU,hUs⟩ := hG.contDiffOn (m:=2) le_rfl (by simp)
  obtain ⟨W,hWU,hWo,hWx⟩ := mem_nhds_iff.mp hU
  have htime : ContinuousAt (fun t : ℝ => (t,x)) 0 := (continuous_id.prodMk continuous_const).continuousAt
  have hh : (0 : ℝ) < (A 0).det := by rw [hA0,Matrix.det_one]; exact zero_lt_one
  filter_upwards [htime.eventually (hWo.mem_nhds hWx),hd.eventually (Ioi_mem_nhds hh)]
    with t ht hp
  have hDt := (hUs (t,x) (hWU ht)).differentiableWithinAt (by decide)
  have hDj : DifferentiableAt ℝ G (t,x) := hDt.differentiableAt (mem_of_superset (hWo.mem_nhds ht) hWU)
  have he : fluxTransferMatrix (fderiv ℝ (fun y : SpaceTimeModel => G (t,y)) x) = A t := by
    ext i j
    rw [fluxTransferMatrix_apply, jointChartSpatialDifferential_eq_slice G t x (eAxis j) hDj]
  change 0 < (fluxTransferMatrix (fderiv ℝ (fun y : SpaceTimeModel => G (t,y)) x)).det
  rwa [he]

theorem actualOriginalDual_pullback_near
    (H : ClassificationInput (M:=M) (S:=S)) (o : ActualOrientationOn H.outside)
    (p : M) (x : SpaceTimeModel) (hx : x ∈ (extChartAt STModel p).target)
    (hD : (extChartAt STModel p).symm x ∈ H.outside) (i j : Ix4) :
    let B := coordTensor (actualOrientedDual o H.g H.F) p
    (fun t : ℝ =>
      let G := chartWrittenFlow H.flow p
      let L := fderiv ℝ (fun y : SpaceTimeModel => G (t,y)) x
      chartB B (G (t,x)) (L (eAxis i)) (L (eAxis j))) =ᶠ[𝓝 (0:ℝ)]
        fun _ => chartB B x (eAxis i) (eAxis j) := by
  let e := extChartAt STModel p
  let G := chartWrittenFlow H.flow p
  let z := e.symm x
  let q : ℝ → SpaceTimeModel := fun t => G (t,x)
  let B := coordTensor (actualOrientedDual o H.g H.F) p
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
    actualFlowSpatial_det_pos_germ H p x hx] with t ht hs hdet
  let L := fderiv ℝ (fun y : SpaceTimeModel => G (t,y)) x
  let J := fluxTransferMatrix L
  have hqt : q t ∈ e.target := e.map_source ht
  have htd : e.symm (q t) ∈ H.outside := by
    change e.symm (e (H.flow.eval t z)) ∈ H.outside
    rw [e.left_inv ht]
    exact H.outside_stationary t hD
  have hF (U : MetricField M) (hU : StationaryTensor H.flow U) :
      coordTensor U p x = J.transpose * coordTensor U p (q t) * J := by
    ext a b
    rw [fluxTransferMatrix_pair,← chartB_axes (coordTensor U p) x a b]
    exact (actualWrittenTensor_pullback H.flow U hU p t x (eAxis a) (eAxis b) hx ht).symm
  have ha := o.sign_unit p x hx hD
  have hb := o.sign_unit p (q t) hqt htd
  change o.sign p (q t) = o.sign p x at hs
  have hP : 0 < o.sign p x * o.sign p (q t) * J.det := by
    rw [hs]
    rcases ha with h | h <;> simpa [h] using hdet
  have hW (y : SpaceTimeModel) (hy : y ∈ e.target) (hdy : e.symm y ∈ H.outside) :
      B y = physicalPointDual (coordTensor H.g p y) (coordTensor H.F p y) (o.sign p y) := by
    ext a b
    rw [physicalPointDual_eq_coord]
    exact actualOrientedDual_chart_receipt o H.g H.F H.lorentz p y hy hdy a b
  have h' := physicalPointDual_covariant _ _ _ _ J _ _ ha hb
    (actualWritten_lorentz_det_negative H.g H.lorentz p hqt)
    (actualWritten_lorentz_det_negative H.g H.lorentz p hx)
    (hF H.g H.metric_stationary) (hF H.F H.field_stationary) hP
  have hR : B x = J.transpose * B (q t) * J := by rwa [← hW x hx hD,← hW _ hqt htd] at h'
  have hi := congrArg (fun P : FourMatrix => P i j) hR
  rw [fluxTransferMatrix_pair,← chartB_axes B x i j] at hi
  exact hi.symm

theorem actualOriginalDual_lie_zero
    (H : ClassificationInput (M:=M) (S:=S)) (o : ActualOrientationOn H.outside)
    (p : M) (x : SpaceTimeModel) (hx : x ∈ (extChartAt STModel p).target)
    (hD : (extChartAt STModel p).symm x ∈ H.outside) (i j : Ix4) :
    lieTwo (fun z a => writtenGenerator H.flow p z a)
      (coordTensor (actualOrientedDual o H.g H.F) p) x i j = 0 := by
  exact actualWrittenLie_of_localPullback H (coordTensor (actualOrientedDual o H.g H.F) p)
    p x hx (actualOrientedDual_metricJet H.actualOutside_isOpen o H.g H.F H.g_smooth
      H.F_smooth H.lorentz p x hx hD)
      (actualOriginalDual_pullback_near H o p x hx hD) i j

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFlowSpatial_det_pos_germ
#print axioms EMClassification.Tod4.actualOriginalDual_pullback_near
#print axioms EMClassification.Tod4.actualOriginalDual_lie_zero