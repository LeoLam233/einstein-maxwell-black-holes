import C30RLead14RealADMResidualReconstructionR2
import C30RLead14LocalRealWeakRoomR2
import TOD4_TOD5_GRAPH_ACTUAL_THE_SAME_COMPACT_STATIONARY_ADM_ZERO_WRITES_ITS_TRUE_FULL_JET_FLUX_WITH_ZERO_TIME_SOURCE_R6

namespace EMClassification.Tod4
open Set Filter Function Metric MeasureTheory TopologicalSpace Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction
noncomputable section

variable {B : Type*} [TopologicalSpace B] [T2Space B]

private theorem c30rTod5_frozen_flux_depends_on_the_same_native_spacetime_event
    (G A : Cov2) (i : Ix4) (j : ActualGraphFullJet)
    (eq : G (actualAxisRepack.symm (j.2.1,j.1))=A (actualAxisRepack.symm (j.2.1,j.1))) :
    actualGraphVerticalFrozenJetFlux G i j=actualGraphVerticalFrozenJetFlux A i j := by
  simp only [actualGraphVerticalFrozenJetFlux,actualGraphVerticalPhysicalFlux,
    chartVolumeDensity,stationaryGraphNormalCoord,stationaryGraphPressure,eq]

private theorem c30rTod5_same_spatial_room_keeps_all_actual_frozen_time_sources
    (G A : Cov2) (j : ActualGraphFullJet)
    (eq : ∀ t : ℝ,G (actualAxisRepack.symm (t,j.1))=A (actualAxisRepack.symm (t,j.1))) :
    actualGraphVerticalOriginalLowerSource G j=actualGraphVerticalOriginalLowerSource A j := by
  have yes (i : Ix4) : actualGraphVerticalFrozenJetTimeSource G i j=
      actualGraphVerticalFrozenJetTimeSource A i j := by
    have e : (fun t : ℝ=>actualGraphVerticalFrozenJetFlux G i (j.1,t,j.2.2))=
        (fun t : ℝ=>actualGraphVerticalFrozenJetFlux A i (j.1,t,j.2.2)) :=
      funext fun t=>c30rTod5_frozen_flux_depends_on_the_same_native_spacetime_event G A i (j.1,t,j.2.2) (eq t)
    unfold actualGraphVerticalFrozenJetTimeSource
    rw [e]
  simp only [actualGraphVerticalOriginalLowerSource,yes]

set_option maxHeartbeats 0 in
/-- On an open true original room of a retained fill, the global
unprojected filled zero is tested by the very original local
spatial function. This preserves its whole frozen time source
and the actual slope pressure. The fixed test lies away from
the physical switch/seam; neither its height nor its Hessian
need agree anywhere outside this true room. Thus successive
different fills may be used in one unchanged native R11 box. -/
theorem c30rTod5_the_unchanged_original_room_receives_the_true_weak_Maximal_equation_from_each_filling
    [ChartedSpace SpaceModel B] [IsManifold CutModel ∞ B]
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A)
    (s : ℝ) (p : B) (u : B→ᵇℝ)
    (C : ∀ q,ContDiffOn ℝ 2 (u∘(A.chart q).symm) (A.chart q).target)
    (P : D.pressureAdmissible s u) (Z : actualFillingCompactADMPhysicalResidual A D s u=0)
    (O : Set SpaceModel) (Oo : IsOpen O) (Oin : O⊆(A.chart p).target)
    (G : Cov2) (w : SpaceModel→ℝ)
    (readH : EqOn w (u∘(A.chart p).symm) O)
    (readG : ∀ t y,y∈O→G (actualAxisRepack.symm (t,y))=D.metricAt s p (actualAxisRepack.symm (t,y))) :
    (∀ y∈O,0<actualGraphNativeFullJetPressure G (actualGraphFullJetDisplay w y)) ∧
    ∀ φ : SpaceModel→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→tsupport φ⊆O→
      (∫ y,stationaryGraphWeakIntegrand
        (fun y i=>actualGraphVerticalFrozenJetFlux G i.succ (actualGraphFullJetDisplay w y))
        (actualGraphVerticalOriginalLowerSource G∘actualGraphFullJetDisplay w) φ y)=0 := by
  let a := u∘(A.chart p).symm
  let F := D.metricAt s p
  have jet (y : SpaceModel) (Y : y∈O) : actualGraphFullJetDisplay w y=actualGraphFullJetDisplay a y := by
    have e : w=ᶠ[𝓝 y]a := by
      filter_upwards [Oo.mem_nhds Y] with z Z
      exact readH Z
    simp only [actualGraphFullJetDisplay,e.eq_of_nhds,e.fderiv_eq]
  have price (y : SpaceModel) (Y : y∈O) :
      0<actualGraphNativeFullJetPressure G (actualGraphFullJetDisplay w y) := by
    rw [jet y Y]
    change 0<stationaryGraphPressure G (fun _ i=>(actualGraphFullJetDisplay a y).2.2 i) (actualAxisRepack.symm (a y,y))
    let q := actualAxisRepack.symm (a y,y)
    let q₀ := actualFillingNativeADMRead p y
    have g : G q=F q₀ := by
      rw [show G q=F q from readG (a y) y Y]
      simp only [q,q₀,F,ActualFillingNativeADMAtlas.metricAt,actualFillingNativeADMRead,
        ContinuousLinearEquiv.apply_symm_apply]
    have slope (i : Ix3) :
        (actualGraphFullJetDisplay a y).2.2 i=actualFillingNativeGraphSlope A u p q₀ i := by
      rw [actualGraph_same_regraph_actual_slope_in_Appendix_axis]
      simp only [q₀,actualFillingNativeGraphSlope,actualFillingNativeADMRead,
        ContinuousLinearEquiv.apply_symm_apply,chartDirectional,a]
    have pp := P p y (Oin Y)
    change 0<stationaryGraphPressure F (actualFillingNativeGraphSlope A u p) q₀ at pp
    change 0<stationaryGraphPressure G (fun _ i=>(actualGraphFullJetDisplay a y).2.2 i) q
    unfold stationaryGraphPressure at pp ⊢
    rw [g]
    simpa only [slope] using pp
  refine ⟨price,?_⟩
  intro φ φS φC φO
  let X := D.registerSameHeight s u C P
  have ex : X.residual=actualFillingCompactADMPhysicalResidual A D s u := by
    funext q
    rw [X.residual_reads_actual_written q q (A.memSource q)] <;> rfl
  obtain ⟨_,_,_,_,tested⟩ := actualFilling_the_same_compact_ADM_physical_zero_pays_the_original_full_jet_weak_law
    A D s u C P (ex.trans Z) p
  have H := tested φ ⟨φS,φC,φO.trans Oin⟩
  have law (y : SpaceModel) :
      stationaryGraphWeakIntegrand
        (fun y i=>actualGraphVerticalFrozenJetFlux G i.succ (actualGraphFullJetDisplay w y))
        (actualGraphVerticalOriginalLowerSource G∘actualGraphFullJetDisplay w) φ y =
      stationaryGraphWeakIntegrand
        (fun y i=>actualGraphVerticalFrozenJetFlux F i.succ (actualGraphFullJetDisplay a y))
        (actualGraphVerticalOriginalLowerSource F∘actualGraphFullJetDisplay a) φ y := by
    by_cases Y : y∈O
    · have f (i : Ix3) :
          actualGraphVerticalFrozenJetFlux G i.succ (actualGraphFullJetDisplay w y)=
          actualGraphVerticalFrozenJetFlux F i.succ (actualGraphFullJetDisplay a y) := by
        rw [jet y Y]
        exact c30rTod5_frozen_flux_depends_on_the_same_native_spacetime_event G F i.succ _ (readG (a y) y Y)
      have g : actualGraphVerticalOriginalLowerSource G (actualGraphFullJetDisplay w y)=
          actualGraphVerticalOriginalLowerSource F (actualGraphFullJetDisplay a y) := by
        rw [jet y Y]
        exact c30rTod5_same_spatial_room_keeps_all_actual_frozen_time_sources G F _ (fun t=>readG t y Y)
      simp only [stationaryGraphWeakIntegrand,Function.comp_apply,f,g]
    · have L : y∉tsupport φ := fun Y' => Y (φO Y')
      have eq : φ=ᶠ[𝓝 y](fun _ : SpaceModel=>(0:ℝ)) := by
        have T : IsClosed (tsupport φ) := isClosed_tsupport φ
        filter_upwards [T.isOpen_compl.mem_nhds (show y∈(tsupport φ)ᶜ from L)] with z Z
        exact not_ne_iff.mp (fun p=>(show z∉tsupport φ from Z) (subset_closure (show z∈Function.support φ from p)))
      have Z : φ y=0 := eq.eq_of_nhds
      have d₀ : fderiv ℝ φ y=0 :=
        eq.fderiv_eq.trans ((hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) y).fderiv)
      simp [stationaryGraphWeakIntegrand,Z,d₀]
  exact (integral_congr_ae (Eventually.of_forall law)).trans H

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_unchanged_original_room_receives_the_true_weak_Maximal_equation_from_each_filling
