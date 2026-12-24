import C30RTod6TheObservedCentralTimeAngleOfTheActualRecedingFiniteHeightsPaysBothAnnularDerivativeAndPressureBoundsWithNoAssumedFirstJetCompactness
import C30RTod6OneMovingObserverInTheActualPuncturedFiniteCollarReadsTheSameThreeSlopesAndPhysicalEventWithoutChoosingAConvexRoomBeforeTheParameter
import C30RTod6TheMeasuredGeometricMaximalGaugeOfEveryActualPositiveFiniteFillingPaysAllTestsOnItsOwnUnmodifiedAnnulusWithTheExactTimeSource

namespace EMClassification.C30RSeatEnds
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace ClassificationInput Tod4 Tod3.ChartCovariance Tod3.RestHarmonic Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel

/-- Measurements on the actual positive, eventually unaltered, buffered cylinder.
The height, geometric maximal gauge, and observer angle refer to the very same
unit normal and graph. No weak test, first-jet bound or admissible global
pressure set is supplied. -/
structure C30RTod6ActualGeometricMeasurementsOnOneOriginalFiniteComparisonAnnulus
 (G:ℝ→Cov2)(δ:ℝ)(s:ℕ→ℝ)(u:ℕ→V→ℝ) where
 z:V
 R:ℝ
 rp:0<R
 first:ℕ
 U:Set (ℝ×E)
 openU:IsOpen U
 gS:∀i j,ContDiffOn ℝ ∞ (fun q:ℝ×E=>G q.1 q.2 i j) U
 gN:∀q∈U,(G q.1 q.2).det<0
 gSym:∀q∈U,(G q.1 q.2).transpose=G q.1 q.2
 gLor:∀q∈U,∃L:E≃L[ℝ]E,∀v w,chartB (G q.1) q.2 v w=graphMinkowskiPair (L v) (L w)
 H:ℝ
 hp:0≤H
 M:ℝ
 mp:0<M
 A:ℝ
 ap:0≤A
 L:ℝ
 lp:0<L
 b:ℝ
 bp:0<b
 regular:∀n≥first,ContDiffOn ℝ 2 (u n) (ball z (2*R))
 height:∀n≥first,∀x∈ball z (2*R),|u n x|≤H
 room:∀a∈Icc δ 1,∀x∈ball z (2*R),∀t:ℝ,|t|≤H→
   let e:=actualAxisRepack.symm (t,x)
   (a,e)∈U ∧ L≤graphActualClockSquare (G a) (axisRead 0) e ∧ b^2≤ -G a e 0 0 ∧
    ∀i k,|G a e i k|≤A
 actual:∀n≥first,∀x∈ball z (2*R),
   let g:=G (s n)
   let j:=actualGraphTiltedRepackImmersion (u n)
   let p:=actualGraphVerticalPhysicalSlope (u n)
   let m:=fun x=>stationaryGraphNormalCoord g p (j x)
   let B:=chartB g (j x)
   B (m x) (m x)= -1 ∧ B (m x) (eAxis 0)<0 ∧
   (∀v,B (m x) (fderiv ℝ j x v)=0) ∧
   -B (m x) (graphActualTemporalObserver g (axisRead 0) (j x))≤M ∧
   actualGraphImmersionMaximalGauge g j m x=0

private theorem tod6_measured_window_at_same_height
 (G:ℝ→Cov2)(δ:ℝ)(s:ℕ→ℝ)(sp:∀n,s n∈Icc δ 1)(u:ℕ→V→ℝ)
 (a:C30RTod6ActualGeometricMeasurementsOnOneOriginalFiniteComparisonAnnulus G δ s u)
 (n:ℕ)(hn:a.first≤n)(x:V)(hx:x∈ball a.z (2*a.R)) : (s n,actualAxisRepack.symm (u n x,x))∈a.U ∧ a.L≤graphActualClockSquare (G (s n)) (axisRead 0) (actualAxisRepack.symm (u n x,x)) ∧ a.b^2≤ -G (s n) (actualAxisRepack.symm (u n x,x)) 0 0 ∧ ∀i k,|G (s n) (actualAxisRepack.symm (u n x,x)) i k|≤a.A :=
   a.room (s n) (sp n) x hx (u n x) (a.height n hn x hx)

private theorem tod6_measured_window_receipt_at_point
 (G:ℝ→Cov2)(δ:ℝ)(s:ℕ→ℝ)(sp:∀n,s n∈Icc δ 1)(u:ℕ→V→ℝ)
 (a:C30RTod6ActualGeometricMeasurementsOnOneOriginalFiniteComparisonAnnulus G δ s u)
 (n:ℕ)(hn:a.first≤n)(x:V)(hx:x∈ball a.z (2*a.R)):
 let g:=G (s n)
 let j:=actualGraphTiltedRepackImmersion (u n)
 let q:=j x
 let B:=chartB g q
 (g q).transpose=g q ∧ IsUnit (g q).det ∧
 (∃I:E≃L[ℝ]E,∀v w,B v w=graphMinkowskiPair (I v) (I w)) ∧
 a.L≤graphActualClockSquare g (axisRead 0) q ∧ a.b^2≤ -g q 0 0 ∧ (∀i k,|g q i k|≤a.A) ∧
 ∃m:E,B m m= -1 ∧ B m (eAxis 0)<0 ∧
  (∀v,B m (fderiv ℝ j x v)=0) ∧ -B m (graphActualTemporalObserver g (axisRead 0) q)≤a.M:=by
 intro g j q B
 let p:=actualGraphVerticalPhysicalSlope (u n)
 let m:=fun y=>stationaryGraphNormalCoord g p (j y)
 have raw:=a.actual n hn x hx
 change B (m x) (m x)= -1 ∧ B (m x) (eAxis 0)<0 ∧
       (∀v,B (m x) (fderiv ℝ j x v)=0) ∧
       -B (m x) (graphActualTemporalObserver g (axisRead 0) q)≤a.M ∧
       actualGraphImmersionMaximalGauge g j m x=0 at raw
 have win:=tod6_measured_window_at_same_height G δ s sp u a n hn x hx
 have room:(s n,q)∈a.U:=win.1
 have sy:(g q).transpose=g q:=a.gSym (s n,q) room
 have dg:IsUnit (g q).det:=isUnit_iff_ne_zero.mpr (a.gN (s n,q) room).ne
 have lor:∃I:E≃L[ℝ]E,∀v w,B v w=graphMinkowskiPair (I v) (I w):=a.gLor (s n,q) room
 exact ⟨sy,dg,lor,win.2.1,win.2.2.1,win.2.2.2,m x,raw.1,raw.2.1,raw.2.2.1,raw.2.2.2.1⟩

private theorem tod6_measured_window_gradient_and_pressure_from_physical_angle
 (G:ℝ→Cov2)(δ:ℝ)(s:ℕ→ℝ)(sp:∀n,s n∈Icc δ 1)(u:ℕ→V→ℝ)
 (a:C30RTod6ActualGeometricMeasurementsOnOneOriginalFiniteComparisonAnnulus G δ s u):
 ∃B:C30RTod6EventualHeightAndSlopeOnOneTruePuncturedFiniteAnnulus u,
 B.z=a.z ∧ B.R=a.R ∧ B.first=a.first ∧ 0<(2*a.M*(Real.sqrt a.L)⁻¹)⁻¹^2 ∧
 ∀n≥a.first,∀x∈ball a.z (2*a.R),(2*a.M*(Real.sqrt a.L)⁻¹)⁻¹^2≤actualGraphNativeFullJetPressure (G (s n)) (actualGraphFullJetDisplay (u n) x):=by
 have closed:closedBall a.z a.R⊆ball a.z (2*a.R):=closedBall_subset_ball (by linarith only [a.rp])
 have hOne:∀n≥a.first,ContDiffOn ℝ 1 (u n) (ball a.z (2*a.R)):=fun n hn=>(a.regular n hn).of_le (by norm_num)
 have hLoc:∀n≥a.first,∀x∈closedBall a.z a.R,|u n x|≤a.H:=fun n hn x hx=>a.height n hn x (closed hx)
 exact c30rTod6_the_same_observed_future_time_angle_constructs_both_inputs_of_the_punctured_annular_compactness_estimate_from_the_original_metric
    G s u a.z a.R a.rp a.first a.H a.M a.A a.L a.b a.hp a.mp a.ap a.lp a.bp hOne hLoc
    (tod6_measured_window_receipt_at_point G δ s sp u a)

private theorem tod6_real_pressure_from_native_display (g:Cov2)(h:V→ℝ)(x:V)
 (pr:0<actualGraphNativeFullJetPressure g (actualGraphFullJetDisplay h x)):
 0<stationaryGraphPressure g (actualGraphVerticalPhysicalSlope h) (actualGraphTiltedRepackImmersion h x):=by
 have eq:actualGraphVerticalPhysicalSlope h (actualGraphTiltedRepackImmersion h x)=fun i=>(actualGraphFullJetDisplay h x).2.2 i:=by
   unfold actualGraphVerticalPhysicalSlope actualGraphTiltedRepackImmersion actualGraphFullJetDisplay
   rw [ContinuousLinearEquiv.apply_symm_apply]
 change 0<stationaryGraphPressure g (fun _ i=>(actualGraphFullJetDisplay h x).2.2 i) (actualGraphTiltedRepackImmersion h x) at pr
 simpa only [stationaryGraphPressure,eq] using pr

private theorem tod6_measured_positive_filling_supplies_its_actual_compact_weak_tests
 (G:ℝ→Cov2)(δ:ℝ)(s:ℕ→ℝ)(sp:∀n,s n∈Icc δ 1)(u:ℕ→V→ℝ)
 (a:C30RTod6ActualGeometricMeasurementsOnOneOriginalFiniteComparisonAnnulus G δ s u)
 (n:ℕ)(hn:a.first≤n)(pr:∀x∈ball a.z a.R,0<actualGraphNativeFullJetPressure (G (s n)) (actualGraphFullJetDisplay (u n) x))
 (φ:V→ℝ)(cf:ContDiff ℝ ∞ φ)(sf:tsupport φ⊆ball a.z a.R):
  (∫x,stationaryGraphWeakIntegrand (fun y i=>actualGraphVerticalFrozenJetFlux (G (s n)) i.succ (actualGraphFullJetDisplay (u n) y))
    (fun y=>actualGraphVerticalOriginalLowerSource (G (s n)) (actualGraphFullJetDisplay (u n) y)) φ x)=0:=by
    let g:=G (s n)
    let j:=actualGraphTiltedRepackImmersion (u n)
    let p:=actualGraphVerticalPhysicalSlope (u n)
    let m:=fun x=>stationaryGraphNormalCoord g p (j x)
    have small:ball a.z a.R⊆ball a.z (2*a.R):=ball_subset_ball (by linarith only [a.rp])
    let incl:E→ℝ×E:=fun y=>(s n,y)
    have ic:ContDiff ℝ ∞ incl:=(contDiff_const (c:=s n)).prodMk contDiff_id
    let W:Opens E:=⟨incl ⁻¹' a.U,a.openU.preimage ic.continuous⟩
    have iW:∀z∈W,(s n,z)∈a.U:=fun _ hW=>hW
    have sg(i k:Ix4):ContDiffOn ℝ ∞ (fun z=>g z i k) W:=by
      exact (a.gS i k).comp ic.contDiffOn iW
    have neg:∀z∈W,(g z).det<0:=fun z hW=>a.gN (s n,z) (iW z hW)
    have sy:∀z∈W,(g z).transpose=g z:=fun z hW=>a.gSym (s n,z) (iW z hW)
    have lor:∀z∈W,∃L:E≃L[ℝ]E,∀v w,chartB g z v w=graphMinkowskiPair (L v) (L w):=
      fun z hW=>a.gLor (s n,z) (iW z hW)
    have reg:ContDiffOn ℝ 2 (u n) (ball a.z a.R):=(a.regular n hn).mono small
    have maps:MapsTo j (ball a.z a.R) W:=by
      intro x hx
      exact (tod6_measured_window_at_same_height G δ s sp u a n hn x (small hx)).1
    have truth(x:V)(hx:x∈ball a.z a.R):0<stationaryGraphPressure g p (j x) ∧
          (∀v,chartB g (j x) (m x) (fderiv ℝ j x v)=0) ∧ actualGraphImmersionMaximalGauge g j m x=0:=by
      have raw:=a.actual n hn x (small hx)
      change chartB g (j x) (m x) (m x)= -1 ∧ chartB g (j x) (m x) (eAxis 0)<0 ∧
       (∀v,chartB g (j x) (m x) (fderiv ℝ j x v)=0) ∧
       -chartB g (j x) (m x) (graphActualTemporalObserver g (axisRead 0) (j x))≤a.M ∧
       actualGraphImmersionMaximalGauge g j m x=0 at raw
      exact ⟨tod6_real_pressure_from_native_display g (u n) x (pr x hx),raw.2.2.1,raw.2.2.2.2⟩
    exact c30rTod6_a_genuinely_maximal_positive_finite_end_graph_pays_every_test_supported_on_its_actual_bounded_annulus_with_the_same_spacetime_source
      g (u n) a.z a.R W sg neg sy lor reg maps truth φ cf sf

private theorem tod6_actual_filling_receives_its_true_Lorentz_coframe_without_changing_the_physical_time (g:Cov2)(x:E)
 (m:∃L:E≃L[ℝ]E,∀v w,chartB g x v w=graphMinkowskiPair (L v) (L w)):
 ∃L:E≃L[ℝ]E,∀v w,actualFillingPair4 (g x) v w=graphMinkowskiPair (L v) (L w):=by
 obtain ⟨L,m⟩:=m;refine ⟨L,?_⟩;intro v w
 have rw0:actualFillingPair4 (g x) v w=chartB g x w v:=by
   rw [actualFillingPair4,chartB_eval];apply Finset.sum_congr rfl;intro i _
   rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro k _;ring
 rw [rw0,m];simp only [graphMinkowskiPair,mul_comm]

private theorem tod6_physical_graph_measurements_give_their_own_no_external_tests_or_slope_estimates
 (G:ℝ→Cov2)(δ:ℝ)(s:ℕ→ℝ)(sp:∀n,s n∈Icc δ 1)(u:ℕ→V→ℝ)
 (a:C30RTod6ActualGeometricMeasurementsOnOneOriginalFiniteComparisonAnnulus G δ s u):
 ∃B:C30RTod6EventualHeightAndSlopeOnOneTruePuncturedFiniteAnnulus u,
 ∃_:C30RTod6TheActualPhysicalDataOnOneEventuallyUnmodifiedComparisonAnnulus G δ s u B,
 B.z=a.z ∧ B.R=a.R ∧ B.first=a.first:=by
 obtain ⟨B,Z,R,N,th,price⟩:=tod6_measured_window_gradient_and_pressure_from_physical_angle G δ s sp u a
 have small:ball a.z a.R⊆ball a.z (2*a.R):=ball_subset_ball (by linarith only [a.rp])
 let cert:C30RTod6TheActualPhysicalDataOnOneEventuallyUnmodifiedComparisonAnnulus G δ s u B:={
  U:=a.U, openU:=a.openU, gS:=a.gS, gN:=a.gN, gSym:=a.gSym,
  gLor:=fun q qq=>tod6_actual_filling_receives_its_true_Lorentz_coframe_without_changing_the_physical_time (G q.1) q.2 (a.gLor q qq),
  H:=a.H, height:=by
    rw [Z,R,N];exact fun n hn x hx=>a.height n hn x (small hx)
  event:=by
    rw [Z,R];intro c cc x hx t ht
    obtain ⟨room,_,time,_⟩:=a.room c cc x (small hx) t ht
    exact ⟨room,by linarith only [time,sq_pos_of_pos a.bp]⟩
  m:=(2*a.M*(Real.sqrt a.L)⁻¹)⁻¹^2, mp:=th, price:=by
    rw [Z,R,N];exact fun n hn x hx=>price n hn x (small hx)
  weak:=by
    rw [Z,R,N];intro n hn
    exact tod6_measured_positive_filling_supplies_its_actual_compact_weak_tests G δ s sp u a n hn (fun x hx=>th.trans_le (price n hn x (small hx)))
 }
 exact ⟨B,cert,Z,R,N⟩

/-- A single parameter, single smooth punctured solution and all its original
moving first derivatives are read from the geometrically maximal fillings.
The genuine time source survives; pressure compactness and the interior
weak law are conclusions of the actual measurements, not new premises. -/
theorem c30rTod6_the_original_receding_finite_maximal_fillings_and_their_true_time_angles_alone_determine_the_smooth_punctured_comparison_at_one_parameter_on_all_moving_cuts
 (G:ℝ→Cov2)(δ:ℝ)(s:ℕ→ℝ)(sp:∀n,s n∈Icc δ 1)(u:ℕ→V→ℝ)
 (a:ℕ→C30RTod6ActualGeometricMeasurementsOnOneOriginalFiniteComparisonAnnulus G δ s u)
 (D:Opens V)(cover:(⋃k:ℕ,ball (a k).z (a k).R)=D):
 ∃(d:ℕ→ℕ)(s₀:ℝ)(w:V→ℝ),StrictMono d ∧ s₀∈Icc δ 1 ∧ Tendsto (fun n=>s (d n)) atTop (𝓝 s₀) ∧
 ContDiffOn ℝ ∞ w D ∧ (∀y∈D,Tendsto (fun n=>actualGraphFullJetDisplay (u (d n)) y) atTop (𝓝 (actualGraphFullJetDisplay w y))) ∧
 (∀y∈D,c30rTod6SameFinitePhysicalMaximalEquation G s₀ w y) ∧
 ∀(K:Set V),IsCompact K→K⊆D→∀(x:ℕ→V),(∀n,x n∈K)→
   ∃(b:ℕ→ℕ)(p:V),StrictMono b ∧ p∈K ∧ Tendsto (fun n=>x (b n)) atTop (𝓝 p) ∧
   Tendsto (fun n=>actualAxisRepack.symm (u (d (b n)) (x (b n)),x (b n))) atTop (𝓝 (actualAxisRepack.symm (w p,p))) ∧
   ∀i:Ix3,Tendsto (fun n=>actualGraphVerticalPhysicalSlope (u (d (b n))) (actualAxisRepack.symm (u (d (b n)) (x (b n)),x (b n))) i) atTop
    (𝓝 (actualGraphVerticalPhysicalSlope w (actualAxisRepack.symm (w p,p)) i)):=by
 classical
 choose A B Z R N using fun k=>tod6_physical_graph_measurements_give_their_own_no_external_tests_or_slope_estimates G δ s sp u (a k)
 exact c30rTod6_a_moving_physical_cut_in_the_same_real_punctured_collar_reads_one_entire_true_maximal_height_and_its_three_original_slopes_after_the_parameter_is_determined
   G δ s sp u A B D (by simpa only [Z,R] using cover)

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_original_receding_finite_maximal_fillings_and_their_true_time_angles_alone_determine_the_smooth_punctured_comparison_at_one_parameter_on_all_moving_cuts
