import TOD4_ACTUAL_MAXWELL_CLOSED_R3

/-! A field need only live on the actual open exterior, and its
stationarity proof need only hold near zero time in a fixed chart. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Manifold Topology BigOperators ContDiff
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem actualWrittenLie_of_localPullback
    (H : ClassificationInput (M:=M) (S:=S)) (B : Cov2) (p : M)
    (x : SpaceTimeModel) (hx : x ∈ (extChartAt STModel p).target)
    (hB : MetricJetAt B x)
    (hPull : ∀ i j : Ix4, (fun t : ℝ =>
      let G := chartWrittenFlow H.flow p
      let L := fderiv ℝ (fun y : SpaceTimeModel => G (t,y)) x
      chartB B (G (t,x)) (L (eAxis i)) (L (eAxis j))) =ᶠ[𝓝 (0:ℝ)]
        fun _ => chartB B x (eAxis i) (eAxis j)) :
    ∀ i j, lieTwo (fun y a => writtenGenerator H.flow p y a) B x i j = 0 := by
  let e := extChartAt STModel p
  let G := chartWrittenFlow H.flow p
  let V := writtenGenerator H.flow p
  let q : ℝ → SpaceTimeModel := fun t => G (t,x)
  let J : Ix4 → ℝ → SpaceTimeModel := fun i t => fderiv ℝ G (t,x) (0,eAxis i)
  have hG : ContDiffAt ℝ 2 G ((0:ℝ),x) := actualWrittenFlow_contDiffAt_two H p x hx
  have hGD : DifferentiableAt ℝ G ((0:ℝ),x) := hG.differentiableAt (by decide)
  have hV : DifferentiableAt ℝ V x :=
    (actualStationaryTensor_lieClosed H H.g H.metric_stationary H.g_smooth p x hx).1
  have hqgerm : (fun y : SpaceTimeModel => G (0,y)) =ᶠ[𝓝 x] id := by
    filter_upwards [(isOpen_extChartAt_target p).mem_nhds hx] with z hz
    change e (H.flow.eval 0 (e.symm z)) = z
    rw [H.flow.zero]
    exact e.right_inv hz
  have hq0 : q 0 = x := hqgerm.self_of_nhds
  have hq : HasDerivAt q (V x) 0 := by
    change HasDerivAt (fun t : ℝ => chartWrittenFlow H.flow p (t,x))
      (writtenGenerator H.flow p x) 0
    rw [writtenGenerator_eq_actual H p x hx]
    exact writtenTime_hasDerivAt_actualT H p x hx
  have hJ0 (i : Ix4) : J i 0 = eAxis i := by
    change fderiv ℝ G (0,x) (0,eAxis i) = eAxis i
    rw [←jointChartSpatialDifferential_eq_slice G 0 x (eAxis i) hGD, hqgerm.fderiv_eq,
      fderiv_id, ContinuousLinearMap.id_apply]
  have hJ (i : Ix4) : HasDerivAt (J i) (fderiv ℝ V x (eAxis i)) 0 :=
    writtenFlowSpatialJacobian_hasDerivAt G x (eAxis i) hG
  obtain ⟨U,hU,hUs⟩ := hG.contDiffOn (m:=2) le_rfl (by simp)
  obtain ⟨W,hWU,hWo,hWx⟩ := mem_nhds_iff.mp hU
  have htime : ContinuousAt (fun t : ℝ => (t,x)) 0 := (continuous_id.prodMk continuous_const).continuousAt
  have hnear := htime.eventually (hWo.mem_nhds hWx)
  have hS (i j : Ix4) : (fun t => chartB B (q t) (J i t) (J j t)) =ᶠ[𝓝 (0:ℝ)]
      fun _ => chartB B x (eAxis i) (eAxis j) := by
    filter_upwards [hnear,hPull i j] with t ht hst
    have hDt := (hUs (t,x) (hWU ht)).differentiableWithinAt (by decide)
    have hDj : DifferentiableAt ℝ G (t,x) := hDt.differentiableAt (mem_of_superset (hWo.mem_nhds ht) hWU)
    change chartB B (q t) (J i t) (J j t) = _
    unfold J
    rw [← jointChartSpatialDifferential_eq_slice G t x (eAxis i) hDj,
      ← jointChartSpatialDifferential_eq_slice G t x (eAxis j) hDj]
    exact hst
  exact lieTwo_eq_zero_of_written_pullback B x V q J hB hV hq0 hq hJ0 hJ hS

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualWrittenLie_of_localPullback