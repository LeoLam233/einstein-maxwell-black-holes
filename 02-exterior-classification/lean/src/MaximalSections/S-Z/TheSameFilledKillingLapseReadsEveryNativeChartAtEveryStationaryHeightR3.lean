import C30RTod5JointPhysicalADMAtlas
import C30RLead14OriginalStrictPressurePriceR2
import TOD4_TOD5_GRAPH_ACTUAL_THE_ORIGINAL_STATIONARY_DIAGONAL_IS_AN_EXACT_NORMALIZED_ZERO_ON_THE_SAME_FILLED_PHYSICAL_ATLAS_R4

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci Tod3.SpinWeak Tod3.StationaryTransform
open scoped Topology ContDiff
noncomputable section

variable {B : Type*} [TopologicalSpace B]

/-- The original global lapse used in the bad-height set is the unit
graph normal paired with the true Killing column in EVERY original
chart. Recentring the graph height by any number does not affect it.
Both the pressure and the signed Killing lapse are read from the
same four-slot tensor and the same original graph derivative. -/
theorem c30rTod5_the_centered_native_filled_lapse_is_the_measured_same_Killing_lapse_in_every_room_and_every_time_origin
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A)
    (s : ℝ) (u : B→ℝ)
    (C : ∀ p,ContDiffOn ℝ 2 (u∘(A.chart p).symm) (A.chart p).target)
    (P : D.pressureAdmissible s u) (p : B) (y : SpaceModel) (Y : y∈(A.chart p).target) (h : ℝ) :
    let x := (A.chart p).symm y
    let w := fun z=>u ((A.chart p).symm z)-h
    let G := D.metricAt s p
    let z := actualGraphTiltedRepackImmersion w y
    let ν := stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope w) z
    let N := actualFillingCenteredNativeLapse A D s x (u∘(A.chart x).symm)
    0<N ∧ N=-chartB G z ν (eAxis 0) ∧
      stationaryGraphPressure G (actualGraphVerticalPhysicalSlope w) z=
        actualFillingCenteredNativePressure A D s x (u∘(A.chart x).symm) := by
  intro x w G z ν N
  let r := fun (q : B) (a : SpaceModel)=>actualFillingNativeADMRead q a
  let y₀ := A.chart x x
  let G₀ := D.metricAt s x
  let a := actualFillingNativeGraphSlope A u
  let J := actualSpatialJacobian (A.transition p x) y
  let M := actualFillingStationaryBlock J
  have Xp : x∈(A.chart p).source := (A.chart p).map_target Y
  have Xx : x∈(A.chart x).source := A.memSource x
  have Z : y₀∈(A.chart x).target := (A.chart x).map_source Xx
  have eq : A.chart p x=y := (A.chart p).right_inv Y
  have met : G (r p y)=M.transpose*G₀ (r x y₀)*M := by
    have q := D.same_metric_overlap s p x x ⟨Xp,Xx⟩
    change G (r p (A.chart p x))=_
      at q
    simpa only [eq,J,M] using q
  have sl : a p (r p y)=J.transpose.mulVec (a x (r x y₀)) := by
    have q := actualFilling_native_graph_slope_same_C2_chart_covector A u r
      (fun q y _=>by simp only [r,actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply]) C
      p x x ⟨Xp,Xx⟩
    change a p (r p (A.chart p x))=
      (actualSpatialJacobian (A.transition p x) (A.chart p x)).transpose.mulVec (a x (r x y₀)) at q
    rwa [eq] at q
  have symmetry (q : B) (a : SpaceModel) (A₀ : a∈(A.chart q).target) :
      (D.metricAt s q (r q a)).transpose=D.metricAt s q (r q a) := by
    change (D.metricAt s q (actualFillingNativeADMRead q a)).transpose=_
    rw [actualFilling_native_ADM_metric_reads_same_spatial_slot]
    unfold actualFillingADMShiftMatrix actualRankMetric
    simp only [one_smul,Matrix.transpose_mul,Matrix.transpose_transpose,D.symmetric q a A₀,Matrix.mul_assoc]
  have gₚ : (G (r p y)).det<0 ∧ (G (r p y)).transpose=G (r p y) :=
    ⟨(actualFilling_native_ADM_metric_same_negative_and_symmetric D s p y Y).1,symmetry p y Y⟩
  have g₀ : (G₀ (r x y₀)).det<0 ∧ (G₀ (r x y₀)).transpose=G₀ (r x y₀) :=
    ⟨(actualFilling_native_ADM_metric_same_negative_and_symmetric D s x y₀ Z).1,symmetry x y₀ Z⟩
  have jU : IsUnit J.det := by
    apply isUnit_iff_ne_zero.mpr
    intro q
    have t := gₚ.1
    simp only [met,Matrix.det_mul,Matrix.det_transpose,M,actualFilling_stationary_block_determinant,
      q,zero_mul,mul_zero] at t
    exact (lt_irrefl _ t)
  have px : stationaryGraphPressure G (a p) (r p y)=
      actualFillingCenteredNativePressure A D s x (u∘(A.chart x).symm) :=
    actualFilling_true_written_pressure_covariance_without_sign J G₀ G (a x) (a p)
      (r x y₀) (r p y) jU (isUnit_iff_ne_zero.mpr g₀.1.ne)
      (by rw [Matrix.transpose_nonsing_inv,g₀.2]) (by rw [Matrix.transpose_nonsing_inv,gₚ.2]) met sl
  have sp : (actualAxisRepack z).2=y := by
    simp only [z,actualGraphTiltedRepackImmersion,ContinuousLinearEquiv.apply_symm_apply]
  have Mz : G z=G (r p y) := by
    change (D.metricAt s p z)=(D.metricAt s p (r p y))
    simp only [ActualFillingNativeADMAtlas.metricAt,sp,r,actualFillingNativeADMRead,
      ContinuousLinearEquiv.apply_symm_apply]
  let W := u∘(A.chart p).symm
  have fD : DifferentiableAt ℝ W y :=
    ((C p).contDiffAt ((A.chart p).open_target.mem_nhds Y)).differentiableAt (by norm_num)
  have dw : fderiv ℝ w y=fderiv ℝ W y := (fD.hasFDerivAt.sub_const h).fderiv
  have sw : actualGraphVerticalPhysicalSlope w z=a p (r p y) := by
    funext i
    change horizonWrittenDualVector (fderiv ℝ w (actualAxisRepack z).2) i =
      actualFillingNativeGraphSlope A u p (r p y) i
    rw [sp,dw]
    simp only [actualFillingNativeGraphSlope,horizonWrittenDualVector,chartDirectional,W,
      r,actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply,endUnitAxis_basis]
  have pr : stationaryGraphPressure G (actualGraphVerticalPhysicalSlope w) z=
      stationaryGraphPressure G (a p) (r p y) := by
    unfold stationaryGraphPressure
    simp only [Mz,sw]
  have Pg : 0<actualFillingCenteredNativePressure A D s x (u∘(A.chart x).symm) :=
    px ▸ P p y Y
  have K := c30rLead14_original_vertical_lapse_reads_reciprocal_true_pressure G w y
  change (G z).transpose=G z→IsUnit (G z).det→
    -chartB G z ν (eAxis 0)=1/Real.sqrt (stationaryGraphPressure G (actualGraphVerticalPhysicalSlope w) z) at K
  have K' := K (Mz.symm ▸ gₚ.2) (Mz.symm ▸ isUnit_iff_ne_zero.mpr gₚ.1.ne)
  refine ⟨inv_pos.mpr (Real.sqrt_pos.mpr Pg),?_,pr.trans px⟩
  rw [pr,px,one_div] at K'
  exact K'.symm

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_centered_native_filled_lapse_is_the_measured_same_Killing_lapse_in_every_room_and_every_time_origin
