import C30RTod5TrueUnchangedRoomReceivesEachFilledWeakGraphR6
import C30RLead14RealADMResidualReconstructionR2
import C30RLead14OriginalStrictPressurePriceR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.StationaryTransform
open scoped Topology Manifold ContDiff BoundedContinuousFunction BigOperators
noncomputable section

variable {B : Type*} [TopologicalSpace B] [T2Space B]
  [ChartedSpace SpaceModel B] [IsManifold CutModel ∞ B]

/-- An unprojected filled zero gives its original stationary flux
equation in every unchanged native room. It also gives a genuinely
positive measured Killing lapse there. The auxiliary shift
parameter on the fill and the native electrovac parameter giving G
do not have to agree. Both the slope and the frozen divergence are
transported by equality of their actual open germs. -/
theorem c30rTod5_each_filled_physical_zero_pays_the_same_uncut_classical_stationary_flux_normal_pressure_and_lapse
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A)
    (s : ℝ) (p : B) (u : B→ᵇℝ)
    (C : ∀ q,ContDiffOn ℝ ∞ (u∘(A.chart q).symm) (A.chart q).target)
    (P : D.pressureAdmissible s u) (Z : actualFillingCompactADMPhysicalResidual A D s u=0)
    (O : Set SpaceModel) (Oo : IsOpen O) (Oin : O⊆(A.chart p).target)
    (G : Cov2) (w : SpaceModel→ℝ)
    (readH : EqOn w (u∘(A.chart p).symm) O)
    (readG : ∀ t y,y∈O→G (actualAxisRepack.symm (t,y))=D.metricAt s p (actualAxisRepack.symm (t,y))) :
    ContDiffOn ℝ ∞ w O ∧ ∀ y∈O,
      let z := actualGraphTiltedRepackImmersion w y
      let f := stationaryGraphPressure G (actualGraphVerticalPhysicalSlope w) z
      let n := stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope w) z
      0<f ∧ (∑ i : Ix3,chartDirectional (endUnitAxis i)
        (actualGraphVerticalFrozenJetFlux G i.succ∘actualGraphFullJetDisplay w) y)=0 ∧
      -chartB G z n (eAxis 0)=1/Real.sqrt f ∧ 0< -chartB G z n (eAxis 0) := by
  let a := u∘(A.chart p).symm
  let F := D.metricAt s p
  have C₂ (q : B) : ContDiffOn ℝ 2 (u∘(A.chart q).symm) (A.chart q).target := (C q).of_le (by simp)
  have weak :=
    c30rTod5_the_unchanged_original_room_receives_the_true_weak_Maximal_equation_from_each_filling
      A D s p u C₂ P Z O Oo Oin G w readH readG
  have flux (i : Ix4) (y : SpaceModel) (Y : y∈O) :
      actualGraphVerticalFrozenJetFlux G i (actualGraphFullJetDisplay w y)=
        actualGraphVerticalFrozenJetFlux F i (actualGraphFullJetDisplay a y) := by
    have e : w=ᶠ[𝓝 y]a := (Oo.eventually_mem Y).mono (fun q Q=>readH Q)
    have j : actualGraphFullJetDisplay w y=actualGraphFullJetDisplay a y := by
      simp only [actualGraphFullJetDisplay,e.eq_of_nhds,e.fderiv_eq]
    rw [j]
    have H : G (actualAxisRepack.symm (a y,y))=F (actualAxisRepack.symm (a y,y)) := readG _ _ Y
    simp only [actualGraphVerticalFrozenJetFlux,actualGraphFullJetDisplay,actualGraphVerticalPhysicalFlux,
      chartVolumeDensity,stationaryGraphNormalCoord,stationaryGraphPressure,H]
  refine ⟨((C p).mono Oin).congr readH,?_⟩
  intro y Y z f n
  have fP : 0<f := by
    change 0<stationaryGraphPressure G (actualGraphVerticalPhysicalSlope w) (actualGraphTiltedRepackImmersion w y)
    rw [c30rLead14_true_tilted_pressure_is_the_actual_full_jet_read]
    exact weak.1 y Y
  have yd : (A.chart p).symm y∈(A.chart p).source := (A.chart p).map_target (Oin Y)
  let b₀ := (A.chart p).symm y
  have E := c30rLead14_stationary_full_jet_divergence_reads_the_same_compact_ADM_residual
    A D s u C₂ P p b₀ yd
  rw [congrFun Z b₀] at E
  change 0=(∑ i : Ix3,chartDirectional (endUnitAxis i)
    (actualGraphVerticalFrozenJetFlux F i.succ∘actualGraphFullJetDisplay a) (A.chart p b₀))/
    actualHorizontalChartDensity (A.metric p) (A.chart p b₀) at E
  have ey : A.chart p b₀=y := (A.chart p).right_inv (Oin Y)
  rw [ey] at E
  have Aeq : (∑ i : Ix3,chartDirectional (endUnitAxis i)
      (actualGraphVerticalFrozenJetFlux F i.succ∘actualGraphFullJetDisplay a) y)=0 :=
    (div_eq_zero_iff.mp E.symm).resolve_right (Real.sqrt_pos.mpr (A.metricPositive p y (Oin Y))).ne'
  have transfer (i : Ix3) : chartDirectional (endUnitAxis i)
      (actualGraphVerticalFrozenJetFlux G i.succ∘actualGraphFullJetDisplay w) y=
      chartDirectional (endUnitAxis i)
        (actualGraphVerticalFrozenJetFlux F i.succ∘actualGraphFullJetDisplay a) y := by
    have K : actualGraphVerticalFrozenJetFlux G i.succ∘actualGraphFullJetDisplay w=ᶠ[𝓝 y]
        actualGraphVerticalFrozenJetFlux F i.succ∘actualGraphFullJetDisplay a :=
      (Oo.eventually_mem Y).mono (fun q Q=>flux i.succ q Q)
    change fderiv ℝ _ y (endUnitAxis i)=fderiv ℝ _ y (endUnitAxis i)
    rw [K.fderiv_eq]
  let z₀ := actualFillingNativeADMRead p y
  have g : G z=F z₀ := by
    change G (actualAxisRepack.symm (w y,y))=F z₀
    rw [readG _ _ Y]
    simp only [F,z₀,ActualFillingNativeADMAtlas.metricAt,actualFillingNativeADMRead,
      ContinuousLinearEquiv.apply_symm_apply]
  have d : IsUnit (G z).det := by
    rw [g]
    exact isUnit_iff_ne_zero.mpr (actualFilling_native_ADM_metric_same_negative_and_symmetric D s p y (Oin Y)).1.ne
  have sy : (G z).transpose=G z := by
    rw [g,show F z₀=D.metricAt s p (actualFillingNativeADMRead p y) from rfl,
      actualFilling_native_ADM_metric_reads_same_spatial_slot]
    unfold actualFillingADMShiftMatrix actualRankMetric
    simp only [one_smul,Matrix.transpose_mul,Matrix.transpose_transpose,D.symmetric p y (Oin Y),Matrix.mul_assoc]
  have l : -chartB G z n (eAxis 0)=1/Real.sqrt f :=
    c30rLead14_original_vertical_lapse_reads_reciprocal_true_pressure G w y sy d
  exact ⟨fP,(Finset.sum_congr rfl (fun i _=>transfer i)).trans Aeq,l,
    l.symm ▸ one_div_pos.mpr (Real.sqrt_pos.mpr fP)⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_each_filled_physical_zero_pays_the_same_uncut_classical_stationary_flux_normal_pressure_and_lapse
