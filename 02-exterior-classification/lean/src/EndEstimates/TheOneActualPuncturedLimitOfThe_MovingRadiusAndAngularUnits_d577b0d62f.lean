import C30RTod6TheActualMeasuredPuncturedAnnulusFeedsItsOwnPositiveLimitPointEveryNativePriceOfTheMovingPhysicalComparisonObserverWithoutAnyAssumedSequenceOfNormalsOrClockAngles
import C30RTod6TheCenteredTimeAngleOfTheSameGraphInEveryActualFiniteEndZoomIsItsFullAnnularAngleOnTheOriginalUnchangedMaximalFilling
import C30RTod6TheSamePuncturedComparisonLimitRetainsTheUniformAngleOfTheOriginalMovingPhysicalTimeObserverAndItsActualPositivePressureOnEveryBufferedAnnulus
namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric Matrix ContinuousLinearMap ClassificationInput Tod4
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic
open scoped Topology BigOperators ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
attribute [local irreducible] chartB graphActualClockSquare graphActualTemporalObserver stationaryGraphNormalCoord stationaryGraphPressure

/-- On each true positive radius the *same* geometric compactness limit
has the measured end-wide angle and the same central clock floor. The
shrinking annulus does not worsen either constant. Only the positivity
witness for the old graph may come from its own local measuring card. -/
theorem c30rTod6_the_actual_punctured_limit_of_the_original_filling_zeros_retains_the_end_wide_measured_time_angle_and_radius_independent_central_clock_floor_in_its_own_physical_units
 {N:Type*}[TopologicalSpace N][ChartedSpace E N][IsManifold STModel ∞ N]
 (X:E→N)(g:ℝ→MetricField N)(μ ν κ ε δ τ M:ℝ)(tp:0<τ)(y:Ω)
 (s:ℕ→ℝ)(sp:∀n,s n∈Icc δ 1)(u:ℕ→V→ℝ)(d:ℕ→ℕ)(co:Tendsto d atTop atTop)
 (s₀:ℝ)(hs:s₀∈Icc δ 1)(ss:Tendsto (fun n=>s (d n)) atTop (𝓝 s₀))
 (h:V→ℝ)(x:V)(xp:0<x 0)(du:DifferentiableAt ℝ h x):
 let G:=fun v=>c30rTod6OriginalPhysicalPositiveZoom X (g v) μ ν κ ε y
 ∀a:C30RTod6ActualGeometricMeasurementsOnOneOriginalFiniteComparisonAnnulus G δ s u,
 x∈ball a.z (2*a.R)→
 Tendsto (fun n=>actualGraphFullJetDisplay (u (d n)) x) atTop (𝓝 (actualGraphFullJetDisplay h x))→
 (∀ᶠ n in atTop, let z:=actualGraphTiltedRepackImmersion (u n) x
   let p:=actualGraphVerticalPhysicalSlope (u n)
   τ/(x 0)^2≤graphActualClockSquare (G (s n)) (axisRead 0) z ∧
   -chartB (G (s n)) z (stationaryGraphNormalCoord (G (s n)) p z) (graphActualTemporalObserver (G (s n)) (axisRead 0) z)≤M)→
 let r:=x 0
 let b:Ω:=(x 1,x 2)
 let c:=endUnitAxis 0
 let S:=c30rTod6TrueRindlerSpatialRecenter r b
 let v:=h∘S
 let w:=actualGraphTiltedRepackImmersion v c
 let H:=c30rTod6OriginalPhysicalPositiveZoom X (g s₀) μ ν κ (ε*r) (y+ε • b)
 let p:=actualGraphVerticalPhysicalSlope v
 let z:=actualGraphTiltedRepackImmersion h x
 c30rTod6TrueRindlerAffineRecenter r b w=z ∧
 |v c|≤a.H ∧ 0<stationaryGraphPressure H p w ∧ τ≤graphActualClockSquare H (axisRead 0) w ∧
 -chartB H w (stationaryGraphNormalCoord H p w) (graphActualTemporalObserver H (axisRead 0) w)≤M:=by
 intro G a hx jets price r b c S v w H p z
 have foot:S c=x:=by
   apply PiLp.ext;intro i;fin_cases i <;> simp [S,c,r,b,c30rTod6TrueRindlerSpatialRecenter,endUnitAxis]
 let P:=actualGraphVerticalPhysicalSlope h
 let zₙ:=fun n=>actualGraphTiltedRepackImmersion (u (d n)) x
 let pₙ:=fun n=>actualGraphVerticalPhysicalSlope (u (d n))
 let m:=(2*a.M*(Real.sqrt a.L)⁻¹)⁻¹^2
 obtain ⟨height,_,_,det,_,_,_,_,coeff,slopes,mpos,old⟩:=
   c30rTod6_the_original_measured_annulus_and_its_true_full_jet_limit_supply_the_entire_moving_price_at_the_old_zoom_center_and_the_same_timelike_limit_metric G δ s sp u a d co s₀ hs ss h x hx jets
 have lower:0<τ/r^2:=div_pos tp (sq_pos_of_pos xp)
 have paid:∀ᶠ n in atTop,m≤stationaryGraphPressure (G (s (d n))) (pₙ n) (zₙ n) ∧
   τ/r^2≤graphActualClockSquare (G (s (d n))) (axisRead 0) (zₙ n) ∧
   -chartB (G (s (d n))) (zₙ n) (stationaryGraphNormalCoord (G (s (d n))) (pₙ n) (zₙ n)) (graphActualTemporalObserver (G (s (d n))) (axisRead 0) (zₙ n))≤M:=by
   filter_upwards [old,co.eventually price] with n h₁ h₂
   exact ⟨h₁.1,h₂⟩
 obtain ⟨pr,cl,_,_,an⟩:=c30rTod6_the_true_maximal_height_sequence_retains_its_original_angular_boost_and_strict_pressure_on_its_own_punctured_spacetime_limit
   (fun n=>G (s (d n))) (G s₀) pₙ P zₙ z det coeff slopes m (τ/r^2) M mpos lower paid
 have df:DifferentiableAt ℝ h (S c):=foot.symm ▸ du
 let j:=actualGraphTiltedRepackImmersion h
 have dt:IsUnit (G s₀ (j (S c))).det:=foot.symm ▸ det
 have cp:0<stationaryGraphPressure (G s₀) P (j (S c)):=foot.symm ▸ (mpos.trans_le pr)
 have cc:0<graphActualClockSquare (G s₀) (axisRead 0) (j (S c)):=foot.symm ▸ (lower.trans_le cl)
 obtain ⟨event,rp,_,rc,ra⟩:=c30rTod6_the_center_angle_in_the_true_moving_rindler_zoom_is_the_original_maximal_graph_angle_at_that_same_cut_point_with_its_own_differential
   X (g s₀) μ ν κ ε r xp y b h c df dt cp cc
 change c30rTod6TrueRindlerAffineRecenter r b w=j (S c) at event
 change stationaryGraphPressure H p w=r^2*stationaryGraphPressure (G s₀) P (j (S c)) at rp
 change graphActualClockSquare H (axisRead 0) w=r^2*graphActualClockSquare (G s₀) (axisRead 0) (j (S c)) at rc
 change -chartB H w (stationaryGraphNormalCoord H p w) (graphActualTemporalObserver H (axisRead 0) w)=
   -chartB (G s₀) (j (S c)) (stationaryGraphNormalCoord (G s₀) P (j (S c))) (graphActualTemporalObserver (G s₀) (axisRead 0) (j (S c))) at ra
 rw [foot] at event rp rc ra
 have ve:v c=h x:=congrArg h foot
 refine ⟨event,ve.symm ▸ height,rp.symm ▸ mul_pos (sq_pos_of_pos xp) (mpos.trans_le pr),?_,ra.symm ▸ an⟩
 rw [rc,mul_comm];exact (div_le_iff₀ (sq_pos_of_pos xp)).mp cl

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_actual_punctured_limit_of_the_original_filling_zeros_retains_the_end_wide_measured_time_angle_and_radius_independent_central_clock_floor_in_its_own_physical_units
