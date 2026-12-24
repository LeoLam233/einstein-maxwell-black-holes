import C30RTod5BothOriginalFinitePhysicalEndKindsGiveTheSameUncutOldSectionItsCentralAngleOnEveryGenuineLateNormalRoom
import C30RTod5TheTrueWrittenAffineClockMeasuresItsExactInverseTimeEntryAndEveryActualComparisonMargin
import C30RTod6TheGenuineCanonicalMaximalGraphThroughoutTheFullPositiveGravityAngularRoomPaysItsPhysicalTimeVectorAndClockAndUsesOnlyItsActualFutureNormal

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric TopologicalSpace C30RSeatEnds ClassificationInput
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic Tod3.StationaryTransform
open scoped Topology ContDiff Manifold BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "A" => (ℝ×ℝ)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
   [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]

private theorem tod5_the_actual_old_finite_native_center_is_in_its_true_box (v:V→ℝ)(B R A₀:ℝ)
    (hr:0<R)(ha:0<A₀)(hb:|v (endUnitAxis 0)|≤B):
    actualGraphTiltedRepackImmersion v (endUnitAxis 0)∈c30rTod5ClosedRectangularPhysicalComparisonBox B R A₀:=by
  let z:=actualGraphTiltedRepackImmersion v (endUnitAxis 0)
  have same:z=c30rTod5CanonicalTravelSlots.symm (v (endUnitAxis 0),1,(0,0)):=by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [z,actualGraphTiltedRepackImmersion,actualAxisRepack,c30rTod5CanonicalTravelSlots,endUnitAxis] <;> rfl
  have read:c30rTod5CanonicalTravelSlots z=(v (endUnitAxis 0),1,(0,0)):=by
    rw [same,c30rTod5CanonicalTravelSlots.apply_symm_apply]
  have t:axisRead 0 z=v (endUnitAxis 0):=by
    have c:=congrArg (fun p:ℝ×ℝ×A=>p.1) read
    exact c
  have r:axisRead 1 z=1:=by
    have c:=congrArg (fun p:ℝ×ℝ×A=>p.2.1) read
    exact c
  have x:axisRead 2 z=0:=by
    have c:=congrArg (fun p:ℝ×ℝ×A=>p.2.2.1) read
    exact c
  have y:axisRead 3 z=0:=by
    have c:=congrArg (fun p:ℝ×ℝ×A=>p.2.2.2) read
    exact c
  change axisRead 0 z∈Icc (-B) B ∧ axisRead 1 z∈Icc (Real.exp (-R)) (Real.exp R) ∧
    axisRead 2 z∈Icc (-A₀) A₀ ∧ axisRead 3 z∈Icc (-A₀) A₀
  rw [t,r,x,y]
  refine ⟨abs_le.mp hb,⟨Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr.le),Real.one_le_exp_iff.mpr hr.le⟩,?_,?_⟩ <;>
    exact ⟨neg_nonpos.mpr ha.le,ha.le⟩

/-- The actual ordinary/mixed original-flight old reader takes a
common spacetime comparison box, a metric frame and an independent
scale/angle tube. They come from the same true physical end and
are consumed here at the *original* parameter 1. No independent
normalized positive pressure, lapse, Lorentz or angle at the physical
center is requested afterwards. -/
theorem c30rTod5_the_old_maximal_roof_on_its_own_true_finite_zoom_uses_the_same_physical_tube_for_pressure_frame_exact_time_and_uniform_central_angle
    (H:ClassificationInput (M:=M) (S:=S))(Q:ActualNormalizedErnstPotentials H)
    (X:E→M)(g:ℝ→Cov2)(U:Opens E)(κ μ ν B:ℝ)(y₀:A)(T:Set A)
    (v:ℝ→A→V→ℝ)(η:ℝ)(ηp:0<η):
    let G:=fun ε y=>c30rTod6OriginalPhysicalPositiveZoom X H.g μ ν κ ε y
    let c:=endUnitAxis 0
    let j:=fun ε y=>actualGraphTiltedRepackImmersion (v ε y)
    let p:=fun ε y=>actualGraphVerticalPhysicalSlope (v ε y)
    (∀ε∈Ioo (0:ℝ) η,∀y∈T,|v ε y c|≤B)→
    c30rTod6AnActualRindlerTubePaysItsGenuineTimeLineAndEveryFutureMaximalGraphOnTheSameBox H Q X g U κ μ ν y₀ T B→
    (∀R A₀:ℝ,0<R→0<A₀→∃d>0,
      ∀y∈closedBall y₀ d,∀ε∈Ioc (0:ℝ) d,∀M₀ t:ℝ,0<t→∀φ:E→ℝ,
      let Z:=c30rTod5ClosedRectangularPhysicalComparisonBox B R A₀
      let z:=j ε y c
      c30rTod6FixedOriginalTrueFiniteEndOpenGeometry H Q X g U κ μ ν ε y Z φ→
      (∀z∈Z,G ε y z 0 0≤ -t ∧ ((G ε y z)⁻¹) 0 0≤ -t)→
      c30rTod6AHeightControlledFutureMaximalGraphHasBoundedPhysicalTimeAngle (G ε y) B R A₀ M₀→
      0<stationaryGraphPressure (G ε y) (p ε y) z ∧
      -chartB (G ε y) z (stationaryGraphNormalCoord (G ε y) (p ε y) z)
        (graphActualTemporalObserver (G ε y) (axisRead 0) z)≤M₀)→
    ∃d>0,∃t>0,∃M₀≥1,∀y∈T∩closedBall y₀ d,∀ε∈Ioc (0:ℝ) d,
      let z:=j ε y c
      IsUnit (G ε y z).det ∧ (G ε y z).transpose=G ε y z ∧
      (∃I:E≃L[ℝ]E,∀a b,chartB (G ε y) z a b=graphMinkowskiPair (I a) (I b)) ∧
      0<stationaryGraphPressure (G ε y) (p ε y) z ∧
      t≤graphActualClockSquare (G ε y) (axisRead 0) z ∧
      chartB (G ε y) z (eAxis 0) (eAxis 0)<0 ∧
      -chartB (G ε y) z (stationaryGraphNormalCoord (G ε y) (p ε y) z)
        (graphActualTemporalObserver (G ε y) (axisRead 0) z)≤M₀:=by
  intro G c j p hb tube old
  obtain ⟨ca,cap,d,dp,t,tp,M₀,Mp,a,b,C,L,rp,ap,_,_,_,_,graph⟩:=tube
  let cr:=(2*κ)⁻¹
  let R:=1+(2*B+2)/cr
  let A₀:=1+(2*B+2)/ca
  let φ:=c30rTod5TrueRectangularLogWallClock cr ca (B+1)
  let Z:=c30rTod5ClosedRectangularPhysicalComparisonBox B R A₀
  obtain ⟨d₁,d₁p,ro⟩:=old R A₀ rp ap
  let k:=min (η/2) (min d d₁)
  have kp:0<k:=lt_min (half_pos ηp) (lt_min dp d₁p)
  refine ⟨k,kp,t,tp,M₀,Mp,?_⟩
  intro y yy ε ep z
  have kd:k≤d:=(min_le_right _ _).trans (min_le_left _ _)
  have kd₁:k≤d₁:=(min_le_right _ _).trans (min_le_right _ _)
  have eh:ε∈Ioo (0:ℝ) η:=⟨ep.1,(ep.2.trans (min_le_left _ _)).trans_lt (half_lt_self ηp)⟩
  have he:ε∈Ioc (0:ℝ) d:=⟨ep.1,ep.2.trans kd⟩
  have h1:ε∈Ioc (0:ℝ) d₁:=⟨ep.1,ep.2.trans kd₁⟩
  have hp:(1:ℝ)∈Icc (0:ℝ) 1:=by constructor <;> norm_num
  obtain ⟨phys,atS⟩:=graph y ⟨yy.1,closedBall_subset_closedBall kd yy.2⟩ ε he
  have eq:c30rTod6OriginalPhysicalPositiveZoom X (c30rGlobalSharpTensor Q 1) μ ν κ ε y=G ε y:=by
    rw [c30rSharpIdentityAtOriginalParameter Q]
  obtain ⟨both,chosen⟩:=atS 1 hp
  rw [eq] at both chosen
  have prices:∀w∈Z,G ε y w 0 0≤ -t ∧ ((G ε y w)⁻¹) 0 0≤ -t:=fun w h=>(both w h).1
  obtain ⟨pr,ang⟩:=ro y (closedBall_subset_closedBall kd₁ yy.2) ε h1 M₀ t tp φ phys prices chosen
  have box:z∈Z:=tod5_the_actual_old_finite_native_center_is_in_its_true_box (v ε y) B R A₀ rp ap (hb ε eh y yy.1)
  obtain ⟨W,Zin,_,sc⟩:=phys
  have metric:=(sc 1 hp).2.2 z (Zin box)
  rw [eq] at metric
  obtain ⟨time,vert⟩:=
    c30rTod5_the_same_true_inverse_and_time_entries_pay_the_literal_comparison_observer_and_vertical_timelikeness
      (G ε y) z t tp (prices z box).2 (prices z box).1
  exact ⟨metric.1,metric.2.1,metric.2.2.1,pr,time,vert,ang⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_old_maximal_roof_on_its_own_true_finite_zoom_uses_the_same_physical_tube_for_pressure_frame_exact_time_and_uniform_central_angle
