import C30RTod6TheActualMaximalFillingsWithTheirOwnMeasuredTimeAnglesAndOriginalZeroGaugeSelectOneSmoothPuncturedEndWithoutExternalAnalyticReceipts
namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric Matrix ContinuousLinearMap ClassificationInput Tod4
open Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford Tod3.RestHarmonic
open TopologicalSpace
open scoped Topology BigOperators ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)

-- Here these are the same named graph functions on both sides. Never expand
-- a Maxwell/metric contraction just to unify its event or its coframe.
attribute [local irreducible] chartB graphActualClockSquare graphActualTemporalObserver stationaryGraphNormalCoord stationaryGraphPressure
set_option diagnostics true

private theorem tod6_price_at_each_original_buffered_annular_point
 (G:ℝ→Cov2)(δ:ℝ)(s:ℕ→ℝ)(sp:∀n,s n∈Icc δ 1)(u:ℕ→V→ℝ)
 (a:C30RTod6ActualGeometricMeasurementsOnOneOriginalFiniteComparisonAnnulus G δ s u)
 (k:ℕ)(late:a.first≤k)(x:V)(hx:x∈ball a.z (2*a.R)):
 let B:=G (s k)
 let P:=actualGraphVerticalPhysicalSlope (u k)
 let z:=actualGraphTiltedRepackImmersion (u k) x
 let n:=stationaryGraphNormalCoord B P z
 (2*a.M*(Real.sqrt a.L)⁻¹)⁻¹^2≤stationaryGraphPressure B P z ∧
 a.L≤graphActualClockSquare B (axisRead 0) z ∧ -chartB B z n (graphActualTemporalObserver B (axisRead 0) z)≤a.M:=by
 intro B P z n
 obtain ⟨place,clock,axis,entries⟩:=a.room (s k) (sp k) x hx (u k x) (a.height k late x hx)
 obtain ⟨unit,future,orth,angle,_⟩:=a.actual k late x hx
 have atz:(s k,z)∈a.U:=place
 have det:IsUnit (B z).det:=isUnit_iff_ne_zero.mpr (a.gN (s k,z) atz).ne
 have pos:=c30rTod5_the_true_central_affine_time_angle_pays_the_same_graph_its_full_gradient_row_and_a_positive_pressure_floor
   B (u k) x n a.M a.A a.L a.b a.ap a.lp a.bp
   (((a.regular k late).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by norm_num))
   (a.gSym (s k,z) atz) det (a.gLor (s k,z) atz) clock axis entries unit future orth angle
 exact ⟨pos.2,clock,angle⟩

private theorem trueZoomSlopeAtOriginalHeight (v:V→ℝ)(x:V)(i:Ix3):
  actualGraphVerticalPhysicalSlope v (actualGraphTiltedRepackImmersion v x) i=(actualGraphFullJetDisplay v x).2.2 i:=by
  unfold actualGraphVerticalPhysicalSlope actualGraphTiltedRepackImmersion actualGraphFullJetDisplay
  rw [ContinuousLinearEquiv.apply_symm_apply]

private theorem trueZoomSlopeConvergenceFromItsOwnJet (v:ℕ→V→ℝ)(h:V→ℝ)(x:V)
 (full:Tendsto (fun j=>actualGraphFullJetDisplay (v j) x) atTop (𝓝 (actualGraphFullJetDisplay h x))) (i:Ix3):
 Tendsto (fun j=>actualGraphVerticalPhysicalSlope (v j) (actualGraphTiltedRepackImmersion (v j) x) i) atTop
   (𝓝 (actualGraphVerticalPhysicalSlope h (actualGraphTiltedRepackImmersion h x) i)):=by
 have grad:Tendsto (fun j=>(actualGraphFullJetDisplay (v j) x).2.2) atTop (𝓝 ((actualGraphFullJetDisplay h x).2.2)):=
   (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp full
 simp only [trueZoomSlopeAtOriginalHeight]
 exact (PiLp.continuous_apply 2 (fun _:Ix3=>ℝ) i).continuousAt.tendsto.comp grad

private theorem originalZoomEventsConverge (v:ℕ→V→ℝ)(h:V→ℝ)(x:V)
 (heights:Tendsto (fun j=>v j x) atTop (𝓝 (h x))):
 Tendsto (fun j=>actualGraphTiltedRepackImmersion (v j) x) atTop (𝓝 (actualGraphTiltedRepackImmersion h x)):=
 actualAxisRepack.symm.continuous.continuousAt.tendsto.comp
   (heights.prodMk_nhds (tendsto_const_nhds (x:=x)))

/-- At a fixed *original normalized annular point* all coefficients, slopes
and the very clock observer in the finite-limit price are read from the
measured fillings. The limit graph is not asked to provide a second
observer, an independent lapse, or convergence of any normals. -/
theorem c30rTod6_the_original_measured_annulus_and_its_true_full_jet_limit_supply_the_entire_moving_price_at_the_old_zoom_center_and_the_same_timelike_limit_metric
 (G:ℝ→Cov2)(δ:ℝ)(s:ℕ→ℝ)(sp:∀n,s n∈Icc δ 1)(u:ℕ→V→ℝ)
 (a:C30RTod6ActualGeometricMeasurementsOnOneOriginalFiniteComparisonAnnulus G δ s u)
 (d:ℕ→ℕ)(cof:Tendsto d atTop atTop)(s₀:ℝ)(hs:s₀∈Icc δ 1)(ss:Tendsto (fun j=>s (d j)) atTop (𝓝 s₀))
 (h:V→ℝ)(x:V)(hx:x∈ball a.z (2*a.R))
 (full:Tendsto (fun j=>actualGraphFullJetDisplay (u (d j)) x) atTop (𝓝 (actualGraphFullJetDisplay h x))):
 let z:=actualGraphTiltedRepackImmersion h x
 let zj:=fun j=>actualGraphTiltedRepackImmersion (u (d j)) x
 let Pj:=fun j=>actualGraphVerticalPhysicalSlope (u (d j))
 let m₀:=(2*a.M*(Real.sqrt a.L)⁻¹)⁻¹^2
 |h x|≤a.H ∧ (s₀,z)∈a.U ∧ (G s₀ z).transpose=G s₀ z ∧ IsUnit (G s₀ z).det ∧
 (∃I:E≃L[ℝ]E,∀v w,chartB (G s₀) z v w=graphMinkowskiPair (I v) (I w)) ∧
 a.L≤graphActualClockSquare (G s₀) (axisRead 0) z ∧ a.b^2≤ -G s₀ z 0 0 ∧ (∀i k,|G s₀ z i k|≤a.A) ∧
 (∀i k:Ix4,Tendsto (fun j=>G (s (d j)) (zj j) i k) atTop (𝓝 (G s₀ z i k))) ∧
 (∀i:Ix3,Tendsto (fun j=>Pj j (zj j) i) atTop (𝓝 (actualGraphVerticalPhysicalSlope h z i))) ∧ 0<m₀ ∧
 ∀ᶠ j in atTop,m₀≤stationaryGraphPressure (G (s (d j))) (Pj j) (zj j) ∧
   a.L≤graphActualClockSquare (G (s (d j))) (axisRead 0) (zj j) ∧
   -chartB (G (s (d j))) (zj j) (stationaryGraphNormalCoord (G (s (d j))) (Pj j) (zj j))
     (graphActualTemporalObserver (G (s (d j))) (axisRead 0) (zj j))≤a.M:=by
 intro z zj Pj m₀
 have later:∀ᶠ j in atTop,a.first≤d j:=cof.eventually (eventually_ge_atTop _)
 have zH : Continuous (fun J : ActualGraphFullJet => J.2.1) := continuous_fst.comp continuous_snd
 have heights:Tendsto (fun j=>u (d j) x) atTop (𝓝 (h x)):=zH.continuousAt.tendsto.comp full
 have bound:|h x|≤a.H:=le_of_tendsto heights.abs (later.mono (fun j late=>a.height (d j) late x hx))
 have front:=a.room s₀ hs x hx (h x) bound
 have place:(s₀,z)∈a.U:=front.1
 have zx:Tendsto zj atTop (𝓝 z):=originalZoomEventsConverge (fun j=>u (d j)) h x heights
 have coeff(i k:Ix4):Tendsto (fun j=>G (s (d j)) (zj j) i k) atTop (𝓝 (G s₀ z i k)):=
   ((a.gS i k).contDiffAt (a.openU.mem_nhds place)).continuousAt.tendsto.comp (ss.prodMk_nhds zx)
 have slopes(i:Ix3):Tendsto (fun j=>Pj j (zj j) i) atTop (𝓝 (actualGraphVerticalPhysicalSlope h z i)):=
   trueZoomSlopeConvergenceFromItsOwnJet (fun j=>u (d j)) h x full i
 have positive:0<m₀:=by dsimp only [m₀];have M:=a.mp;have L:=a.lp;positivity
 refine ⟨bound,place,a.gSym (s₀,z) place,isUnit_iff_ne_zero.mpr (a.gN (s₀,z) place).ne,a.gLor (s₀,z) place,
   front.2.1,front.2.2.1,front.2.2.2,coeff,slopes,positive,?_⟩
 exact later.mono (fun j late=>tod6_price_at_each_original_buffered_annular_point G δ s sp u a (d j) late x hx)

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_original_measured_annulus_and_its_true_full_jet_limit_supply_the_entire_moving_price_at_the_old_zoom_center_and_the_same_timelike_limit_metric
