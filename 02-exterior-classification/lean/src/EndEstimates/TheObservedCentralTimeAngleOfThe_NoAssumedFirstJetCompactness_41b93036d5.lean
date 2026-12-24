import C30RTod6EveryRecedingGenuineFiniteMaximalFillingOnThePuncturedHalfCollarConvergesAtOneParameterWithoutAnySuppliedJetCompactnessOrGlobalLimitGraph
import C30RTod5TheTrueCentralAffineTimeObserverConvertsItsActualAngleToBothNativeSlopeAndPressurePricesR2

namespace EMClassification.C30RSeatEnds
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace Tod4 Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel

/-- The measured original future angle on the actual affine zoom.
The quantitative hypotheses are the metric's entries and its two
temporal margins in the same true frame; the full written slope and
the pressure estimate here are *outputs*, including for a graph
moving with the approximating parameter. -/
theorem c30rTod6_the_same_observed_future_time_angle_constructs_both_inputs_of_the_punctured_annular_compactness_estimate_from_the_original_metric
 (G:ℝ→Cov2)(s:ℕ→ℝ)(u:ℕ→V→ℝ)(z:V)(R:ℝ)(rp:0<R)(first:ℕ)(H M A L b:ℝ)
 (hp:0≤H)(mp:0<M)(ap:0≤A)(lp:0<L)(bp:0<b)
 (hc:∀n≥first,ContDiffOn ℝ 1 (u n) (ball z (2*R)))
 (bound:∀n≥first,∀x∈closedBall z R,|u n x|≤H)
 (measure:∀n≥first,∀x∈ball z (2*R),
   let g:=G (s n)
   let j:=actualGraphTiltedRepackImmersion (u n)
   let q:=j x
   let B:=chartB g q
   (g q).transpose=g q ∧ IsUnit (g q).det ∧
   (∃I:E≃L[ℝ]E,∀v w,B v w=graphMinkowskiPair (I v) (I w)) ∧
   L≤graphActualClockSquare g (axisRead 0) q ∧ b^2≤ -g q 0 0 ∧ (∀i k,|g q i k|≤A) ∧
   ∃nrm:E,B nrm nrm= -1 ∧ B nrm (eAxis 0)<0 ∧
    (∀v,B nrm (fderiv ℝ j x v)=0) ∧ -B nrm (graphActualTemporalObserver g (axisRead 0) q)≤M):
 ∃a:C30RTod6EventualHeightAndSlopeOnOneTruePuncturedFiniteAnnulus u,
 a.z=z ∧ a.R=R ∧ a.first=first ∧
 0<(2*M*(Real.sqrt L)⁻¹)⁻¹^2 ∧
 ∀n≥first,∀x∈ball z (2*R),(2*M*(Real.sqrt L)⁻¹)⁻¹^2≤actualGraphNativeFullJetPressure (G (s n)) (actualGraphFullJetDisplay (u n) x):=by
 let D:=M*Real.sqrt A/b
 let C:NNReal:=⟨max H (∑i:Ix3,D*‖endUnitAxis i‖),hp.trans (le_max_left _ _)⟩
 have cc:∀n≥first,∀x∈ball z (2*R),
    (∀i:Ix3,|(actualGraphFullJetDisplay (u n) x).2.2 i|≤D) ∧
    (2*M*(Real.sqrt L)⁻¹)⁻¹^2≤actualGraphNativeFullJetPressure (G (s n)) (actualGraphFullJetDisplay (u n) x):=by
   intro n hn x hx
   obtain ⟨sy,det,lor,cl,tl,vals,tim,unit,fut,orth,angle⟩:=measure n hn x hx
   obtain ⟨grad,pr⟩:=c30rTod5_the_true_central_affine_time_angle_pays_the_same_graph_its_full_gradient_row_and_a_positive_pressure_floor
     (G (s n)) (u n) x tim M A L b ap lp bp (((hc n hn).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt one_ne_zero) sy det lor cl tl vals unit fut orth angle
   have slope:actualGraphVerticalPhysicalSlope (u n) (actualStationaryGraphWrittenInclusion (u n) x)=fun k=>(actualGraphFullJetDisplay (u n) x).2.2 k:=by
     unfold actualGraphVerticalPhysicalSlope actualStationaryGraphWrittenInclusion actualGraphFullJetDisplay
     rw [ContinuousLinearEquiv.apply_symm_apply]
   have actual:actualGraphNativeFullJetPressure (G (s n)) (actualGraphFullJetDisplay (u n) x)=stationaryGraphPressure (G (s n)) (actualGraphVerticalPhysicalSlope (u n)) (actualStationaryGraphWrittenInclusion (u n) x):=by
     unfold actualGraphNativeFullJetPressure
     change stationaryGraphPressure (G (s n)) (fun _ k=>(actualGraphFullJetDisplay (u n) x).2.2 k) (actualStationaryGraphWrittenInclusion (u n) x)=_
     simp only [stationaryGraphPressure,slope]
   exact ⟨fun i=>by rw [actualGraph_same_regraph_actual_slope_in_Appendix_axis];exact grad i,by rw [actual];exact pr⟩
 have nd(n:ℕ)(hn:first≤n)(x:V)(hx:x∈ball z (2*R)):‖(actualGraphFullJetDisplay (u n) x).2.2‖≤C:=by
   let v:V:=(actualGraphFullJetDisplay (u n) x).2.2
   calc ‖v‖=‖∑i:Ix3,v i•endUnitAxis i‖:=congrArg norm (sum_smul_endUnitAxis v).symm
        _≤∑i:Ix3,‖v i•endUnitAxis i‖:=norm_sum_le _ _
        _≤∑i:Ix3,D*‖endUnitAxis i‖:=by
          apply Finset.sum_le_sum;intro i _
          simpa only [norm_smul,Real.norm_eq_abs] using mul_le_mul_of_nonneg_right ((cc n hn x hx).1 i) (norm_nonneg (endUnitAxis i))
        _≤(C:ℝ):=le_max_right _ _
 exact ⟨⟨z,R,rp,first,C,hc,fun n hn x hx=>(bound n hn x hx).trans (le_max_left _ _),nd⟩,
   rfl,rfl,rfl,by positivity,fun n hn x hx=>(cc n hn x hx).2⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_same_observed_future_time_angle_constructs_both_inputs_of_the_punctured_annular_compactness_estimate_from_the_original_metric
