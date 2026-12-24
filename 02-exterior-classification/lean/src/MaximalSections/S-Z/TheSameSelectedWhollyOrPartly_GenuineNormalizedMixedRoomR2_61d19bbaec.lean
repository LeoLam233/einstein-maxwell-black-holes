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
variable {M S C D:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]
  [TopologicalSpace C][ChartedSpace Ω C][IsManifold I₂ ∞ C][TopologicalSpace D]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

/-- The actually attained or partially missing finite end is read
in the physical marked mixed chart. The old roof, original label
homeomorphism, genuine G-actions and the full original scaled center
all belong to that same choice. -/
theorem c30rTod5_both_selected_mixed_finite_geometries_pay_the_actual_old_corotating_sections_complete_center_for_the_regular_meridian_in_their_own_normal_units
    (adm N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (e:OpenPartialHomeomorph Q (ℝ×C))(u:Q→ℝ)(h:ℝ×C→ℝ)
    (mark:C≃ₜD)(J:Ω×D→M)(P:StationaryFlow C)(κ l η:ℝ)(kp:0<κ)(ηp:0<η)
    (flight:∀r∈Ioo (0:ℝ) η,∀t w,(r*Real.exp (κ*t),r*Real.exp (-(κ*t)))∈truePositiveNormalSquare η→
      H.flow.eval t (J ((r,r),mark w))=J ((r*Real.exp (κ*t),r*Real.exp (-(κ*t))),mark (P.eval t w)))
    (event:∀s>l,∀w,(N.product (0,e.symm (s,w))).val=J ((Real.exp (-s),Real.exp (-s)),mark w))
    (i:D)(A:OriginalCountedPhysicalRindlerPatch H J κ i)(W:OriginalCountedSignedSharpRindlerRoom Qe adm A)
    (B:ℝ)(B0:0≤B)(d:H.actualOutsideOpen):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let a:=mark.toOpenPartialHomeomorph.trans A.θ
    let X:=A.X
    let T₀:=((fun x:E=>(x 2,x 3)) '' W.K)
    let O:Set (ℝ×C):=Ioi l×ˢuniv
    let inv:=fun z:ℝ×C=>(z.1,P.eval (-h z) z.2)
    let v:=fun ε y x=>h (-Real.log (c30rTod5FiniteZoomSpaceRadius ε x),a.symm (c30rTod5FiniteZoomSpaceAngle y ε x))
    let G:=fun ε y=>c30rTod6OriginalPhysicalPositiveZoom X H.g 1 1 κ ε y
    let p:=fun ε y=>actualGraphVerticalPhysicalSlope (v ε y)
    ContMDiff CutModel RModel ∞ u→
    (∀q:Q,c30rTod5CofinalNativeMaximalAt N Qe 1 q (c30rNativeHeight H u q))→
    ContMDiffOn I₂ I₂ ∞ a.symm a.target→ContMDiffOn PC RModel ∞ h O→(∀z∈O,|h z|≤B)→EqOn (u∘e.symm∘inv) h O→
    ∃d₀>0,∃m>0,∃M₀≥1,∀y∈T₀∩closedBall (A.θ i) d₀,∀ε∈Ioc (0:ℝ) d₀,
      let z:=actualGraphTiltedRepackImmersion (v ε y) (endUnitAxis 0)
      IsUnit (G ε y z).det ∧ (G ε y z).transpose=G ε y z ∧
      (∃I:E≃L[ℝ]E,∀a b,chartB (G ε y) z a b=graphMinkowskiPair (I a) (I b)) ∧
      0<stationaryGraphPressure (G ε y) (p ε y) z ∧
      m≤graphActualClockSquare (G ε y) (axisRead 0) z ∧ chartB (G ε y) z (eAxis 0) (eAxis 0)<0 ∧
      -chartB (G ε y) z (stationaryGraphNormalCoord (G ε y) (p ε y) z)
        (graphActualTemporalObserver (G ε y) (axisRead 0) z)≤M₀:=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro a X T₀ O inv v G p us law bs hs hb read
  have tube: c30rTod6AnActualRindlerTubePaysItsGenuineTimeLineAndEveryFutureMaximalGraphOnTheSameBox H Qe X W.g W.O κ 1 1 (A.θ i) T₀ B:=
    c30rTod6_the_actual_mixed_positive_gravity_graph_has_uniform_time_lines_dual_clocks_and_interior_angles_with_no_external_timelike_vertical_assumption Qe adm W 1 1 B zero_lt_one zero_lt_one kp B0
  have ai:A.θ i∈a.target:=by
    have f:i∈A.θ.source:=A.use A.center
    have pre:mark.symm i∈a.source:=by
      change mark.symm i∈mark.toOpenPartialHomeomorph.source ∧ mark (mark.symm i)∈A.θ.source
      exact ⟨mem_univ _,(mark.apply_symm_apply i).symm ▸ f⟩
    have read:a (mark.symm i)=A.θ i:=by
      change A.θ (mark (mark.symm i))=A.θ i
      rw [mark.apply_symm_apply]
    rw [←read]
    exact a.map_source pre
  refine c30rTod5_the_old_maximal_roof_on_its_own_true_finite_zoom_uses_the_same_physical_tube_for_pressure_frame_exact_time_and_uniform_central_angle
    H Qe X W.g W.O κ 1 1 B (A.θ i) T₀ v (Real.exp (-l)) (Real.exp_pos _) ?_ tube ?_
  · intro ε ep y _
    have late:l< -Real.log ε:=by
      have r:=Real.log_lt_log ep.1 ep.2
      rw [Real.log_exp] at r
      linarith only [r]
    have H₀:=hb (-Real.log ε,a.symm y) (show (-Real.log ε,a.symm y)∈O from ⟨late,mem_univ _⟩)
    have R₀:c30rTod5FiniteZoomSpaceRadius ε (endUnitAxis 0)=ε:=by
      simp [c30rTod5FiniteZoomSpaceRadius,endUnitAxis]
    have A₀:c30rTod5FiniteZoomSpaceAngle y ε (endUnitAxis 0)=y:=by
      ext <;> simp [c30rTod5FiniteZoomSpaceAngle,endUnitAxis]
    simpa only [v,R₀,A₀] using H₀
  · intro R A₀ R0 A0
    obtain ⟨d₀,dp,yes⟩:=c30rTod5_the_actual_mixed_finite_end_supplies_the_same_old_corotating_sections_true_pressure_and_angle_on_every_small_physical_comparison_room
      N Qe e u h mark J P κ l η kp ηp flight event i A W.O W.g W.domain (A.θ i) ai B R A₀ B0 R0 A0 d us law bs hs hb read
    refine ⟨d₀,dp,?_⟩
    intro y yy ε ep M₀ t tp φ Z z geom both angle
    have q:=yes y yy ε ep M₀ t tp φ geom both angle
    dsimp only at q
    simp only [one_mul] at q
    obtain ⟨positive,paid⟩:=q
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
#print axioms EMClassification.Tod4.c30rTod5_both_selected_mixed_finite_geometries_pay_the_actual_old_corotating_sections_complete_center_for_the_regular_meridian_in_their_own_normal_units
