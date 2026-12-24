import C30RTod5TheSameRealNondegenerateComparisonTubeActuallyRegistersTheOldUncutSectionAndReturnsItsMeasuredCentralAngleR2
import C30RTod5EveryLateFiniteComparisonRectangleHasOneActualOpenWindowOfBothCertifiedPhysicalFlightsAndTheSameAngularRoomR2

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix ContinuousLinearMap C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "PC" => (RModel.prod I₂)
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace V S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C][ChartedSpace Ω C]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H


/-- The ordinary normalized Gaussian finite end now uses its
literal true positive flight on every late angular and radial room.
The original one uncut section supplies the graph and local equation. -/
theorem c30rTod5_the_actual_ordinary_finite_end_supplies_the_same_old_corotating_sections_true_pressure_and_angle_on_every_small_physical_comparison_room
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (e:OpenPartialHomeomorph Q (ℝ×C))(u:Q→ℝ)(h:ℝ×C→ℝ)
    (J:ℝ→ℝ×C→M)(P:StationaryFlow C)(κ σ l η:ℝ)(kp:0<κ)(ss:σ^2=1)(ηp:0<η)
    (flight:∀r∈Ioo (0:ℝ) η,∀v:ℝ×C,∀t:ℝ,H.flow.eval t (J r v)=J r (v.1+σ*t,P.eval (σ*t) v.2))
    (event:∀s>l,∀y,(N.product (0,e.symm (s,y))).val=
      J ((κ/2)*Real.exp (-s)^2) (-((2*s-Real.log (κ/2))/(2*κ)),y))
    (i:C)(Fermi:TopologicalSpace.Opens E)(g:ℝ→Cov2)
    (Xs:∀z∈Fermi,0<z 0→0<z 1→ContMDiffAt NativeSpaceTimeModel STModel ∞ (actualArmSpacetimeRead J κ i) z)
    (y₀:Ω)(yD:y₀∈(chartAt Ω i).target)
    (B R A:ℝ)(B0:0≤B)(Rp:0<R)(Ap:0<A)(d:H.actualOutsideOpen):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let a:=chartAt Ω i
    let X:=actualArmSpacetimeRead J κ i
    let μ:=Real.sqrt (κ/2)
    let ν:=μ⁻¹
    let phase:=fun t:ℝ=>P.eval (σ*t)
    let O:Set (ℝ×C):=Ioi l×ˢuniv
    let inv:=fun z:ℝ×C=>(z.1,phase (-h z) z.2)
    let Z:=c30rTod5ClosedRectangularPhysicalComparisonBox B R A
    ContMDiff CutModel RModel ∞ u →
    (∀q:Q,c30rTod5CofinalNativeMaximalAt N Qe 1 q (c30rNativeHeight H u q)) →
    ContMDiffOn I₂ I₂ ∞ a.symm a.target →
    ContMDiffOn PC RModel ∞ h O → (∀z∈O,|h z|≤B) →
    EqOn (u∘e.symm∘inv) h O →
    ∃d₀>0,∀y∈closedBall y₀ d₀,∀ε∈Ioc (0:ℝ) d₀,∀M₀ δ:ℝ,0<δ→∀φ:E→ℝ,
      let G:=c30rTod6OriginalPhysicalPositiveZoom X H.g μ ν κ ε y
      let K:={x:V| |c30rTod5FiniteComparisonLog R x|≤R ∧ |x 1|≤A ∧ |x 2|≤A}
      let v:=fun x:V=>σ*h (-Real.log (c30rTod5FiniteZoomSpaceRadius ε x),a.symm (c30rTod5FiniteZoomSpaceAngle y ε x))
      let j:=actualGraphTiltedRepackImmersion v
      let p:=actualGraphVerticalPhysicalSlope v
      let n:=fun x=>stationaryGraphNormalCoord G p (j x)
      c30rTod6FixedOriginalTrueFiniteEndOpenGeometry H Qe X g Fermi κ μ ν ε y Z φ →
      (∀z∈Z,G z 0 0≤ -δ ∧ ((G z)⁻¹) 0 0≤ -δ) →
      c30rTod6AHeightControlledFutureMaximalGraphHasBoundedPhysicalTimeAngle G B R A M₀ →
      (∀x∈K,0<stationaryGraphPressure G p (j x)) ∧
      ∀x:V,x 0=1→x 1=0→x 2=0→
        -chartB G (j x) (n x) (graphActualTemporalObserver G (axisRead 0) (j x))≤M₀:=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro a X μ ν phase O inv Z us law as hs hb read
  obtain ⟨δ₀,pδ,readδ⟩:=
    c30rTod5_the_same_physical_finite_comparison_rectangle_has_its_actual_open_flight_room_on_every_later_true_scale
      a.target a.open_target y₀ yD B R A l κ η Ap.le kp ηp
  refine ⟨δ₀,pδ,?_⟩
  intro y yy ε ep M₀ δ dp φ G K v j p n geom bounds compare
  obtain ⟨W,Wo,Zin,readW⟩:=readδ y yy ε ep
  have mp:0<μ:=Real.sqrt_pos.mpr (half_pos kp)
  have np:0<ν:=inv_pos.mpr mp
  have flip(t:ℝ):σ * -(σ*t) = -t:=by linear_combination (-t)*ss
  have act(z:E)(hz:z∈W)(_: (c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ ν κ z)∈Fermi)
      (_:0<axisRead 1 z): X (c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ ν κ z)=
        (N.product (σ*axisRead 0 z,e.symm (-Real.log (c30rTod5FiniteZoomMaterialRadius ε z),
          phase (-(σ*axisRead 0 z)) (a.symm (c30rTod5FiniteZoomMaterialAngle y ε z))))).val:=by
    obtain ⟨deep,ang,rp,small,_,_⟩:=readW z hz
    have out:=c30rTod5_the_literal_ordinary_gaussian_zoom_reads_the_same_rebased_orbit_and_clock_at_every_point_of_its_actual_positive_window
      N e J P κ σ l η ε kp ss flight event i y z rp deep small ang
    simpa only [phase,flip] using out
  exact c30rTod5_the_same_actual_general_finite_comparison_room_measures_the_real_old_section_without_any_local_normal_or_maximality_hypothesis
    N Qe e a u phase h l B ε σ y ep.1 ss B0 R A M₀ Rp Ap X g Fermi κ μ ν δ
    mp np dp φ d W Wo us law as hs hb read
    (fun z Zz=>let s:=readW z (Zin Zz);⟨s.1,s.2.1⟩) Zin act Xs geom bounds compare

/-- The same marked fully or partially attained finite end now uses its
literal true positive flight on every late angular and radial room.
The original one uncut section supplies the graph and local equation. -/
theorem c30rTod5_the_actual_mixed_finite_end_supplies_the_same_old_corotating_sections_true_pressure_and_angle_on_every_small_physical_comparison_room
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (e:OpenPartialHomeomorph Q (ℝ×C))(u:Q→ℝ)(h:ℝ×C→ℝ)
    {D:Type*}[TopologicalSpace D]
    (mark:C≃ₜD)(J:Ω×D→M)(P:StationaryFlow C)(κ l η:ℝ)(kp:0<κ)(ηp:0<η)
    (flight:∀r∈Ioo (0:ℝ) η,∀t w,(r*Real.exp (κ*t),r*Real.exp (-(κ*t)))∈truePositiveNormalSquare η→
      H.flow.eval t (J ((r,r),mark w))=J ((r*Real.exp (κ*t),r*Real.exp (-(κ*t))),mark (P.eval t w)))
    (event:∀s>l,∀w,(N.product (0,e.symm (s,w))).val=J ((Real.exp (-s),Real.exp (-s)),mark w))
    (i:D)(A₀:OriginalCountedPhysicalRindlerPatch H J κ i)(Fermi:TopologicalSpace.Opens E)(g:ℝ→Cov2)
    (live:(Fermi:Set E)⊆A₀.O)
    (y₀:Ω)(yD:y₀∈(mark.toOpenPartialHomeomorph.trans A₀.θ).target)
    (B R A:ℝ)(B0:0≤B)(Rp:0<R)(Ap:0<A)(d:H.actualOutsideOpen):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let a:=mark.toOpenPartialHomeomorph.trans A₀.θ
    let X:=A₀.X
    let μ:ℝ:=1
    let ν:ℝ:=1
    let phase:=P.eval
    let O:Set (ℝ×C):=Ioi l×ˢuniv
    let inv:=fun z:ℝ×C=>(z.1,phase (-h z) z.2)
    let Z:=c30rTod5ClosedRectangularPhysicalComparisonBox B R A
    ContMDiff CutModel RModel ∞ u →
    (∀q:Q,c30rTod5CofinalNativeMaximalAt N Qe 1 q (c30rNativeHeight H u q)) →
    ContMDiffOn I₂ I₂ ∞ a.symm a.target →
    ContMDiffOn PC RModel ∞ h O → (∀z∈O,|h z|≤B) →
    EqOn (u∘e.symm∘inv) h O →
    ∃d₀>0,∀y∈closedBall y₀ d₀,∀ε∈Ioc (0:ℝ) d₀,∀M₀ δ:ℝ,0<δ→∀φ:E→ℝ,
      let G:=c30rTod6OriginalPhysicalPositiveZoom X H.g μ ν κ ε y
      let K:={x:V| |c30rTod5FiniteComparisonLog R x|≤R ∧ |x 1|≤A ∧ |x 2|≤A}
      let v:=fun x:V=>(1:ℝ)*h (-Real.log (c30rTod5FiniteZoomSpaceRadius ε x),a.symm (c30rTod5FiniteZoomSpaceAngle y ε x))
      let j:=actualGraphTiltedRepackImmersion v
      let p:=actualGraphVerticalPhysicalSlope v
      let n:=fun x=>stationaryGraphNormalCoord G p (j x)
      c30rTod6FixedOriginalTrueFiniteEndOpenGeometry H Qe X g Fermi κ μ ν ε y Z φ →
      (∀z∈Z,G z 0 0≤ -δ ∧ ((G z)⁻¹) 0 0≤ -δ) →
      c30rTod6AHeightControlledFutureMaximalGraphHasBoundedPhysicalTimeAngle G B R A M₀ →
      (∀x∈K,0<stationaryGraphPressure G p (j x)) ∧
      ∀x:V,x 0=1→x 1=0→x 2=0→
        -chartB G (j x) (n x) (graphActualTemporalObserver G (axisRead 0) (j x))≤M₀:=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro a X μ ν phase O inv Z us law as hs hb read
  obtain ⟨δ₀,pδ,readδ⟩:=
    c30rTod5_the_same_physical_finite_comparison_rectangle_has_its_actual_open_flight_room_on_every_later_true_scale
      a.target a.open_target y₀ yD B R A l κ η Ap.le kp ηp
  refine ⟨δ₀,pδ,?_⟩
  intro y yy ε ep M₀ δ dp φ G K v j p n geom bounds compare
  obtain ⟨W,Wo,Zin,readW⟩:=readδ y yy ε ep
  have mp:0<μ:=zero_lt_one
  have np:0<ν:=zero_lt_one
  have ss:(1:ℝ)^2=1:=one_pow 2
  have Xs:∀z∈Fermi,0<z 0→0<z 1→ContMDiffAt NativeSpaceTimeModel STModel ∞ X z:=
    fun z w za zb=>(A₀.positive_room z (live w) za zb).1.1
  have act(z:E)(hz:z∈W)(ready: (c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ ν κ z)∈Fermi)
      (_:0<axisRead 1 z): X (c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ ν κ z)=
        (N.product ((1:ℝ)*axisRead 0 z,e.symm (-Real.log (c30rTod5FiniteZoomMaterialRadius ε z),
          phase (-((1:ℝ)*axisRead 0 z)) (a.symm (c30rTod5FiniteZoomMaterialAngle y ε z))))).val:=by
    obtain ⟨deep,_,_,_,rp,normals⟩:=readW z hz
    have out:=c30rTod5_the_literal_mixed_normal_zoom_reads_the_same_marked_orbit_and_clock_at_every_point_of_its_actual_positive_window
      N e mark J κ η l ε P flight event i A₀ y z rp deep normals (live ready)
    simpa only [one_mul] using out
  exact c30rTod5_the_same_actual_general_finite_comparison_room_measures_the_real_old_section_without_any_local_normal_or_maximality_hypothesis
    N Qe e a u phase h l B ε (1:ℝ) y ep.1 ss B0 R A M₀ Rp Ap X g Fermi κ μ ν δ
    mp np dp φ d W Wo us law as hs hb read
    (fun z Zz=>let s:=readW z (Zin Zz);⟨s.1,s.2.1⟩) Zin act Xs geom bounds compare

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_ordinary_finite_end_supplies_the_same_old_corotating_sections_true_pressure_and_angle_on_every_small_physical_comparison_room
#print axioms EMClassification.Tod4.c30rTod5_the_actual_mixed_finite_end_supplies_the_same_old_corotating_sections_true_pressure_and_angle_on_every_small_physical_comparison_room
