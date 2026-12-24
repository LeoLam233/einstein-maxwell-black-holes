import TOD4_ACTUAL_WRITTEN_PULLBACK_R2
import TOD4_LIE_FROM_WRITTEN_PULLBACK_R2
import TOD4_WRITTEN_STATIONARY_JETS_R2

/-! The Cartan consequence for the same physical Maxwell field. The
generator and the moving tangent slots are read from the original action. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped ContDiff Manifold Topology
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

def writtenGenerator (φ : StationaryFlow M) (p : M) (x : SpaceTimeModel) : SpaceTimeModel :=
  fderiv ℝ (chartWrittenFlow φ p) ((0:ℝ),x) (1,0)

theorem writtenTime_hasDerivAt_actualT
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (x : SpaceTimeModel)
    (hx : x ∈ (extChartAt STModel p).target) :
    let e := extChartAt STModel p
    HasDerivAt (fun t : ℝ => chartWrittenFlow H.flow p (t,x))
      (mfderiv STModel 𝓘(ℝ,SpaceTimeModel) e (e.symm x) (H.T (e.symm x)) : SpaceTimeModel) 0 := by
  let e := extChartAt STModel p
  let G := chartWrittenFlow H.flow p
  let c : ℝ → M := fun t => H.flow.eval t (e.symm x)
  have hcs : c 0 ∈ e.source := by
    change H.flow.eval 0 (e.symm x) ∈ e.source
    rw [H.flow.zero]
    exact e.map_target hx
  have h0 : c 0 = e.symm x := H.flow.zero _
  obtain ⟨hC,hT⟩ := H.complete_generator (e.symm x)
  have hcd : MDifferentiableAt RModel STModel c 0 := hC.contMDiffAt.mdifferentiableAt (by simp)
  have hjet := (chronologyActualForwardChartJet c p 0 hcd hcs).1
  change HasDerivAt (fun t : ℝ => G (t,x))
    (mfderiv STModel 𝓘(ℝ,SpaceTimeModel) e (c 0) (velocity c 0) : SpaceTimeModel) 0 at hjet
  have hvel : velocity c 0 = H.T (c 0) := hT 0
  let L (z : M) : SpaceTimeModel :=
    mfderiv STModel 𝓘(ℝ,SpaceTimeModel) e z (H.T z)
  rw [hvel] at hjet
  change HasDerivAt (fun t : ℝ => G (t,x)) (L (c 0)) 0 at hjet
  rw [h0] at hjet
  exact hjet

theorem writtenGenerator_eq_actual
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (x : SpaceTimeModel)
    (hx : x ∈ (extChartAt STModel p).target) :
    let e := extChartAt STModel p
    writtenGenerator H.flow p x =
      mfderiv STModel 𝓘(ℝ,SpaceTimeModel) e (e.symm x) (H.T (e.symm x)) := by
  let e := extChartAt STModel p
  let G := chartWrittenFlow H.flow p
  let W : SpaceTimeModel := mfderiv STModel 𝓘(ℝ,SpaceTimeModel) e (e.symm x) (H.T (e.symm x))
  have hjet : HasDerivAt (fun t : ℝ => G (t,x)) W 0 :=
    writtenTime_hasDerivAt_actualT H p x hx
  have hG : DifferentiableAt ℝ G ((0:ℝ),x) :=
    (actualWrittenFlow_contDiffAt_two H p x hx).differentiableAt (by decide)
  change fderiv ℝ G ((0:ℝ),x) (1,0) = W
  rw [← jointChartTimeDifferential_eq_slice G 0 1 x hG]
  calc
    _ = (ContinuousLinearMap.toSpanSingleton ℝ W) 1 :=
      congrArg (fun D : ℝ →L[ℝ] SpaceTimeModel => D 1) hjet.hasFDerivAt.fderiv
    _ = W := by change (1 : ℝ) • W = W; exact one_smul ℝ W

theorem actualStationaryTensor_lieClosed
    (H : ClassificationInput (M:=M) (S:=S)) (F : MetricField M)
    (hF : StationaryTensor H.flow F) (hs : SmoothTwoTensor F)
    (p : M) (x : SpaceTimeModel) (hx : x ∈ (extChartAt STModel p).target) :
    let V := writtenGenerator H.flow p
    DifferentiableAt ℝ V x ∧
      ∀ i j, lieTwo (fun y a => V y a) (coordTensor F p) x i j = 0 := by
  let B := coordTensor F p
  let e := extChartAt STModel p
  let G := chartWrittenFlow H.flow p
  let V := writtenGenerator H.flow p
  let q : ℝ → SpaceTimeModel := fun t => G (t,x)
  let J : Ix4 → ℝ → SpaceTimeModel := fun i t => fderiv ℝ G (t,x) (0,eAxis i)
  have hG : ContDiffAt ℝ 2 G ((0:ℝ),x) := actualWrittenFlow_contDiffAt_two H p x hx
  have hGD : DifferentiableAt ℝ G ((0:ℝ),x) := hG.differentiableAt (by decide)
  have hV : DifferentiableAt ℝ V x := by
    have hC : ContDiffAt ℝ 1 (fderiv ℝ G) ((0:ℝ),x) := hG.fderiv_right (m:=1) (by decide)
    have hline := (hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) x).prodMk (hasFDerivAt_id (𝕜:=ℝ) x)
    let L := ContinuousLinearMap.apply ℝ SpaceTimeModel ((1,0) : ℝ × SpaceTimeModel)
    exact L.differentiableAt.comp x ((hC.differentiableAt one_ne_zero).comp x hline.differentiableAt)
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
  have hφ : ContinuousAt (fun t : ℝ => H.flow.eval t (e.symm x)) 0 :=
    (H.flow_smooth.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
  have hQ : H.flow.eval 0 (e.symm x) ∈ e.source := by rw [H.flow.zero]; exact e.map_target hx
  have hphys := hφ.eventually ((isOpen_extChartAt_source p).mem_nhds hQ)
  have hS (i j : Ix4) : (fun t => chartB B (q t) (J i t) (J j t)) =ᶠ[𝓝 (0:ℝ)]
      fun _ => chartB B x (eAxis i) (eAxis j) := by
    filter_upwards [hnear,hphys] with t ht hst
    have hDt := (hUs (t,x) (hWU ht)).differentiableWithinAt (by decide)
    have hDj : DifferentiableAt ℝ G (t,x) := hDt.differentiableAt (mem_of_superset (hWo.mem_nhds ht) hWU)
    have hR := actualWrittenTensor_pullback H.flow F hF p t x (eAxis i) (eAxis j) hx hst
    change chartB B (q t) (J i t) (J j t) = _
    unfold J
    rw [← jointChartSpatialDifferential_eq_slice G t x (eAxis i) hDj,
      ← jointChartSpatialDifferential_eq_slice G t x (eAxis j) hDj]
    exact hR
  exact ⟨hV, lieTwo_eq_zero_of_written_pullback B x V q J
    (actualMetricJetAt F hs p x hx) hV hq0 hq hJ0 hJ hS⟩

def physicalOneCoord
    (F : MetricField M) (T : (y : M) → TVec y)
    (p : M) (x : SpaceTimeModel) : SpaceTimeModel →L[ℝ] ℝ :=
  let e := extChartAt STModel p
  (F (e.symm x) (T (e.symm x))).comp (mfderiv STModel STModel e.symm x)

theorem actualClosedContraction_electric
    (H : ClassificationInput (M:=M) (S:=S))
    (p : M) (x : SpaceTimeModel) (hx : x ∈ (extChartAt STModel p).target) (i j : Ix4) :
    chartPartial (fun y => physicalOneCoord H.F H.T p y (eAxis j)) x i =
    chartPartial (fun y => physicalOneCoord H.F H.T p y (eAxis i)) x j := by
  let V := writtenGenerator H.flow p
  have h (a : Ix4) : (fun y => physicalOneCoord H.F H.T p y (eAxis a)) =ᶠ[𝓝 x]
      fun y => contractTwo (fun y b => V y b) (coordTensor H.F p) y a := by
    filter_upwards [(isOpen_extChartAt_target p).mem_nhds hx] with y hy
    let e := extChartAt STModel p
    let W : SpaceTimeModel → SpaceTimeModel := fun z =>
      mfderiv STModel 𝓘(ℝ,SpaceTimeModel) e (e.symm z) (H.T (e.symm z))
    have hv : V y = W y := writtenGenerator_eq_actual H p y hy
    have he :
        contractTwo (fun z b => V z b) (coordTensor H.F p) y a =
          contractTwo (fun z b => W z b) (coordTensor H.F p) y a := by
      unfold contractTwo
      apply Finset.sum_congr rfl
      intro b _
      change V y b * coordTensor H.F p y b a = W y b * coordTensor H.F p y b a
      exact congrArg (fun w : SpaceTimeModel => w b * coordTensor H.F p y b a) hv
    exact (chartPhysicalContraction_axes H.T H.F p y hy a).symm.trans he.symm
  have hd (a b : Ix4) : chartPartial (fun y => physicalOneCoord H.F H.T p y (eAxis a)) x b =
    chartPartial (fun y => contractTwo (fun y c => V y c) (coordTensor H.F p) y a) x b :=
    congrArg (fun L : SpaceTimeModel →L[ℝ] ℝ => L (eAxis b)) (h a).fderiv_eq
  rw [hd j i, hd i j]
  obtain ⟨hV,hLie⟩ := actualStationaryTensor_lieClosed H H.F H.field_stationary H.F_smooth p x hx
  exact sub_eq_zero.mp (actualMaxwell_electricContractionClosed H.g H.F H.equations
    H.F_alt H.F_smooth p x hx (fun y a => V y a)
    (fun a => (axisRead a).differentiableAt.comp x hV) hLie i j)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.writtenTime_hasDerivAt_actualT
#print axioms EMClassification.Tod4.writtenGenerator_eq_actual
#print axioms EMClassification.Tod4.actualStationaryTensor_lieClosed
#print axioms EMClassification.Tod4.actualClosedContraction_electric

