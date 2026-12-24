import C30RTod5TheSameActualNativeOldFiniteZoomAndItsTruePhysicalTubeDirectlyPayAllOriginalCenterPressureTimeAndAngleReadings

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric TopologicalSpace C30RSeatEnds ClassificationInput
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic Tod3.StationaryTransform
open scoped Topology ContDiff Manifold BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "PC" => (RModel.prod I₂)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S][TopologicalSpace C][ChartedSpace Ω C][IsManifold I₂ ∞ C]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

/-- The counted positive ordinary Gaussian end, with its own two
normal scalings, pays the measured center of the true old graph at
every nearby actual angle and all small physical radii. In particular
the subsequent regular meridian can use its own radius as the scale
without a second angle or a second maximal graph. -/
theorem c30rTod5_the_same_actual_ordinary_positive_end_and_its_true_old_corotating_roof_pay_each_normalized_center_needed_for_the_same_regular_meridian
    (adm N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (e:OpenPartialHomeomorph Q (ℝ×C))(u:Q→ℝ)(h:ℝ×C→ℝ)
    (J:ℝ→ℝ×C→M)(P:StationaryFlow C)(κ σ T l η:ℝ)
    (kp:0<κ)(ss:σ^2=1)(ηp:0<η)
    (flight:∀r∈Ioo (0:ℝ) η,∀v:ℝ×C,∀t:ℝ,H.flow.eval t (J r v)=J r (v.1+σ*t,P.eval (σ*t) v.2))
    (event:∀s>l,∀y,(N.product (0,e.symm (s,y))).val=
      J ((κ/2)*Real.exp (-s)^2) (-((2*s-Real.log (κ/2))/(2*κ)),y))
    (i:C)(A:ActualNativeGaussianFermiWriter H J κ T i)
    (W:OriginalCountedSignedSharpOrdinaryRoom Qe adm A)
    (B:ℝ)(B0:0≤B)(d:H.actualOutsideOpen):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let a:=chartAt Ω i
    let X:=actualArmSpacetimeRead J κ i
    let μ:=Real.sqrt (κ/2)
    let ν:=μ⁻¹
    let phase:=fun t:ℝ=>P.eval (σ*t)
    let O:Set (ℝ×C):=Ioi l×ˢuniv
    let inv:=fun z:ℝ×C=>(z.1,phase (-h z) z.2)
    let T₀:=((fun x:E=>(x 2,x 3)) '' W.K)
    let v:=fun ε y x=>σ*h (-Real.log (c30rTod5FiniteZoomSpaceRadius ε x),a.symm (c30rTod5FiniteZoomSpaceAngle y ε x))
    let G:=fun ε y=>c30rTod6OriginalPhysicalPositiveZoom X H.g μ ν κ ε y
    let p:=fun ε y=>actualGraphVerticalPhysicalSlope (v ε y)
    ContMDiff CutModel RModel ∞ u→
    (∀q:Q,c30rTod5CofinalNativeMaximalAt N Qe 1 q (c30rNativeHeight H u q))→
    ContMDiffOn PC RModel ∞ h O→(∀z∈O,|h z|≤B)→EqOn (u∘e.symm∘inv) h O→
    ∃d₀>0,∃m>0,∃M₀≥1,∀y∈T₀∩closedBall (a i) d₀,∀ε∈Ioc (0:ℝ) d₀,
      let z:=actualGraphTiltedRepackImmersion (v ε y) (endUnitAxis 0)
      IsUnit (G ε y z).det ∧ (G ε y z).transpose=G ε y z ∧
      (∃I:E≃L[ℝ]E,∀a b,chartB (G ε y) z a b=graphMinkowskiPair (I a) (I b)) ∧
      0<stationaryGraphPressure (G ε y) (p ε y) z ∧
      m≤graphActualClockSquare (G ε y) (axisRead 0) z ∧ chartB (G ε y) z (eAxis 0) (eAxis 0)<0 ∧
      -chartB (G ε y) z (stationaryGraphNormalCoord (G ε y) (p ε y) z)
        (graphActualTemporalObserver (G ε y) (axisRead 0) z)≤M₀:=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro a X μ ν phase O inv T₀ v G p us law hs hb read
  have μp:0<μ:=Real.sqrt_pos.mpr (half_pos kp)
  have νp:0<ν:=inv_pos.mpr μp
  have tube: c30rTod6AnActualRindlerTubePaysItsGenuineTimeLineAndEveryFutureMaximalGraphOnTheSameBox H Qe X W.g W.O κ μ ν (a i) T₀ B:=
    c30rTod6_the_actual_ordinary_positive_gravity_graph_has_uniform_time_lines_dual_clocks_and_interior_angles_with_no_external_timelike_vertical_assumption Qe adm W μ ν B μp νp kp B0
  have hsX:∀z∈W.O,0<z 0→0<z 1→ContMDiffAt NativeSpaceTimeModel STModel ∞ X z:=
    fun z hz z₀ z₁=>(A.raw z (W.domain hz) z₀ z₁).1.1
  have bs:ContMDiffOn I₂ I₂ ∞ a.symm a.target:=contMDiffOn_chart_symm (I:=I₂) (n:=∞) (x:=i)
  have ai:a i∈a.target:=a.map_source (mem_chart_source Ω i)
  refine c30rTod5_the_old_maximal_roof_on_its_own_true_finite_zoom_uses_the_same_physical_tube_for_pressure_frame_exact_time_and_uniform_central_angle
    H Qe X W.g W.O κ μ ν B (a i) T₀ v (Real.exp (-l)) (Real.exp_pos _) ?_ tube ?_
  · intro ε ep y _
    have late:l< -Real.log ε:=by
      have r:=Real.log_lt_log ep.1 ep.2
      rw [Real.log_exp] at r
      linarith only [r]
    have H₀:=hb (-Real.log ε,a.symm y) (show (-Real.log ε,a.symm y)∈O from ⟨late,mem_univ _⟩)
    have Sabs:|σ|=1:=by rw [←Real.sqrt_sq_eq_abs,ss,Real.sqrt_one]
    have R₀:c30rTod5FiniteZoomSpaceRadius ε (endUnitAxis 0)=ε:=by
      simp [c30rTod5FiniteZoomSpaceRadius,endUnitAxis]
    have A₀:c30rTod5FiniteZoomSpaceAngle y ε (endUnitAxis 0)=y:=by
      ext <;> simp [c30rTod5FiniteZoomSpaceAngle,endUnitAxis]
    simpa only [v,R₀,A₀,abs_mul,Sabs,one_mul] using H₀
  · intro R A₀ R0 A0
    obtain ⟨d₀,dp,yes⟩:=c30rTod5_the_actual_ordinary_finite_end_supplies_the_same_old_corotating_sections_true_pressure_and_angle_on_every_small_physical_comparison_room
      N Qe e u h J P κ σ l η kp ss ηp flight event i W.O W.g hsX (a i) ai B R A₀ B0 R0 A0 d us law bs hs hb read
    refine ⟨d₀,dp,?_⟩
    intro y yy ε ep M₀ t tp φ Z z geom both angle
    obtain ⟨positive,paid⟩:=yes y yy ε ep M₀ t tp φ geom both angle
    let c:=endUnitAxis 0
    have c0:c 0=1:=by simp [c,endUnitAxis]
    have c1:c 1=0:=by simp [c,endUnitAxis]
    have c2:c 2=0:=by simp [c,endUnitAxis]
    have Rexp:Real.exp (-R-1)≤1:=Real.exp_le_one_iff.mpr (by linarith only [R0])
    have rad:|c30rTod5FiniteComparisonLog R c|≤R:=by
      simp only [c30rTod5FiniteComparisonLog,c0,max_eq_right Rexp,Real.log_one,abs_zero]
      exact R0.le
    exact ⟨positive c ⟨rad,by simp [c1,A0.le],by simp [c2,A0.le]⟩,paid c c0 c1 c2⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_actual_ordinary_positive_end_and_its_true_old_corotating_roof_pay_each_normalized_center_needed_for_the_same_regular_meridian
