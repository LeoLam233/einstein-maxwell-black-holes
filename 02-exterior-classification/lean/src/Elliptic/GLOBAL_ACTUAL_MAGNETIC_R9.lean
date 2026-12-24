import TOD4_ORIGINAL_DUAL_STATIONARITY_R6
import TOD4_GLOBAL_ACTUAL_ELECTRIC
import GEODESIC_ACTUAL_IMMERSION_KOSZUL_R6

/-! The second original real potential lives on the same exterior, with
the same orientation in every real chart. Its primitive is not chosen
on a branch of the transformed potentials. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Manifold Topology BigOperators ContDiff
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem chartB_metricJet_differentiableAt (B : Cov2) (x : SpaceTimeModel) (hB : MetricJetAt B x) :
    DifferentiableAt ℝ (chartB B) x := by
  exact MetricJetAt.chartB_diff hB

theorem actualPhysicalOneCoord_differentiable_localJet
    (H : ClassificationInput (M:=M) (S:=S)) (F : MetricField M)
    (p : M) (x : SpaceTimeModel) (hx : x ∈ (extChartAt STModel p).target)
    (hJet : MetricJetAt (coordTensor F p) x) :
    DifferentiableAt ℝ (physicalOneCoord F H.T p) x := by
  let V := writtenGenerator H.flow p
  have hV : DifferentiableAt ℝ V x :=
    (actualStationaryTensor_lieClosed H H.g H.metric_stationary H.g_smooth p x hx).1
  have hB : DifferentiableAt ℝ (chartB (coordTensor F p)) x :=
    chartB_metricJet_differentiableAt _ _ hJet
  have he : physicalOneCoord F H.T p =ᶠ[𝓝 x] fun y => chartB (coordTensor F p) y (V y) := by
    let e := extChartAt STModel p
    filter_upwards [(isOpen_extChartAt_target p).mem_nhds hx] with y hy
    ext v
    rw [chartB_physical]
    change F (e.symm y) (H.T (e.symm y)) (mfderiv STModel STModel e.symm y v) =
      F (e.symm y) (mfderiv STModel STModel e.symm y (V y)) (mfderiv STModel STModel e.symm y v)
    dsimp only [V]
    rw [writtenGenerator_eq_actual H p y hy,
      physicalTangent_chart_right_inverse p y hy (H.T (e.symm y))]
  exact (hB.clm_apply hV).congr_of_eventuallyEq he

theorem actualClosedContraction_magnetic
    (H : ClassificationInput (M:=M) (S:=S)) (o : ActualOrientationOn H.outside)
    (p : M) (x : SpaceTimeModel) (hx : x ∈ (extChartAt STModel p).target)
    (hd : (extChartAt STModel p).symm x ∈ H.outside) (i j : Ix4) :
    let B := actualOrientedDual o H.g H.F
    chartPartial (fun y => physicalOneCoord B H.T p y (eAxis j)) x i =
    chartPartial (fun y => physicalOneCoord B H.T p y (eAxis i)) x j := by
  let B := actualOrientedDual o H.g H.F
  let V := writtenGenerator H.flow p
  have h (a : Ix4) : (fun y => physicalOneCoord B H.T p y (eAxis a)) =ᶠ[𝓝 x]
      fun y => contractTwo (fun y b => V y b) (coordTensor B p) y a := by
    filter_upwards [(isOpen_extChartAt_target p).mem_nhds hx] with y hy
    let e := extChartAt STModel p
    let W : SpaceTimeModel → SpaceTimeModel := fun z =>
      mfderiv STModel 𝓘(ℝ,SpaceTimeModel) e (e.symm z) (H.T (e.symm z))
    have hv : V y = W y := writtenGenerator_eq_actual H p y hy
    have he :
        contractTwo (fun z b => V z b) (coordTensor B p) y a =
          contractTwo (fun z b => W z b) (coordTensor B p) y a := by
      unfold contractTwo
      apply Finset.sum_congr rfl
      intro b _
      change V y b * coordTensor B p y b a = W y b * coordTensor B p y b a
      exact congrArg (fun w : SpaceTimeModel => w b * coordTensor B p y b a) hv
    exact (chartPhysicalContraction_axes H.T B p y hy a).symm.trans he.symm
  have hC (a b : Ix4) : chartPartial (fun y => physicalOneCoord B H.T p y (eAxis a)) x b =
    chartPartial (fun y => contractTwo (fun y c => V y c) (coordTensor B p) y a) x b :=
    congrArg (fun L : SpaceTimeModel →L[ℝ] ℝ => L (eAxis b)) (h a).fderiv_eq
  have hV : DifferentiableAt ℝ V x :=
    (actualStationaryTensor_lieClosed H H.g H.metric_stationary H.g_smooth p x hx).1
  have hB := actualOrientedDual_metricJet H.actualOutside_isOpen o H.g H.F H.g_smooth H.F_smooth
    H.lorentz p x hx hd
  have hbalt : IsAlternating B := actualOrientedDual_isAlternating o H.g H.F
  have hLie := actualOriginalDual_lie_zero H o p x hx hd i j
  have hcl := actualDual_closed H.actualOutside_isOpen H.g H.F B H.equations
    (actualOrientedDual_on o H.g H.F H.lorentz) p x hx hd
  change chartPartial (fun y => physicalOneCoord B H.T p y (eAxis j)) x i = _
  rw [hC j i,hC i j]
  apply sub_eq_zero.mp
  change dOne (contractTwo (fun y b => V y b) (coordTensor B p)) x i j = 0
  rw [cartanTwo (fun y b => V y b) (coordTensor B p) x i j
    (fun a => (axisRead a).differentiableAt.comp x hV) hB
    (coordTensor_skew B hbalt p), hLie]
  simp [hcl]

theorem actualMagneticPrimitive_near
    (H : ClassificationInput (M:=M) (S:=S)) (o : ActualOrientationOn H.outside)
    (p : M) (hp : p ∈ H.outside) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ H.outside ∧
      ∃ f : M → ℝ, ∀ y ∈ U, HasMFDerivAt STModel RModel f y (actualOrientedDual o H.g H.F y (H.T y)) := by
  let B := actualOrientedDual o H.g H.F
  let e := extChartAt STModel p
  let z := e p
  let W := e.target ∩ e.symm ⁻¹' H.outside
  have hep : p ∈ e.source := mem_extChartAt_source p
  have hz : z ∈ e.target := e.map_source hep
  have hW : IsOpen W :=
    (continuousOn_extChartAt_symm p).isOpen_inter_preimage (isOpen_extChartAt_target p) H.actualOutside_isOpen
  have hzW : z ∈ W := ⟨hz, by change e.symm (e p) ∈ H.outside; rwa [e.left_inv hep]⟩
  have hA : DifferentiableOn ℝ (physicalOneCoord B H.T p) W := fun y hy =>
    (actualPhysicalOneCoord_differentiable_localJet H B p y hy.1
      (actualOrientedDual_metricJet H.actualOutside_isOpen o H.g H.F H.g_smooth H.F_smooth
        H.lorentz p y hy.1 hy.2)).differentiableWithinAt
  obtain ⟨r,hr,hsub,f,hf⟩ :=
    trueChartPoincare_near (physicalOneCoord B H.T p) W hW hA
      (fun y hy => actualClosedContraction_magnetic H o p y hy.1 hy.2) z hzW
  refine ⟨e.source ∩ e ⁻¹' Metric.ball z r, ?_, ⟨hep, Metric.mem_ball_self hr⟩,
    ?_, f ∘ e, ?_⟩
  · exact (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p) Metric.isOpen_ball
  · intro y hy
    have hdy : e.symm (e y) ∈ H.outside := (hsub hy.2).2
    rwa [e.left_inv hy.1] at hdy
  · intro y hy
    exact actualPhysicalOneCoord_potential_readback H.T B p y hy.1 f (hf (e y) hy.2)

theorem actualGlobalMagneticPrimitive_stationary
    (H : ClassificationInput (M:=M) (S:=S)) (o : ActualOrientationOn H.outside) :
    let B := actualOrientedDual o H.g H.F
    ∃ f : M → ℝ, (∀ x ∈ H.outside, HasMFDerivAt STModel RModel f x (B x (H.T x))) ∧
      ∀ x ∈ H.outside, ∀ t : ℝ, f (H.flow.eval t x) = f x := by
  let B := actualOrientedDual o H.g H.F
  let _ : LocallyPathConnectedSpace H.outside := actualOutside_locallyPathConnected H
  let _ : SimplyConnectedSpace H.outside := H.actualOutside_simplyConnected
  obtain ⟨b⟩ : Nonempty H.outside := inferInstance
  obtain ⟨f,hf⟩ := actualGlobalPrimitive_of_local H.outside H.actualOutside_isOpen b
    (fun x => B x (H.T x)) (actualMagneticPrimitive_near H o)
  exact ⟨f,hf,fun x hx t => originalPrimitive_stationary H B (actualOrientedDual_isAlternating o H.g H.F)
      H.outside H.outside_stationary f hf x hx t⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualPhysicalOneCoord_differentiable_localJet
#print axioms EMClassification.Tod4.actualClosedContraction_magnetic
#print axioms EMClassification.Tod4.actualGlobalMagneticPrimitive_stationary