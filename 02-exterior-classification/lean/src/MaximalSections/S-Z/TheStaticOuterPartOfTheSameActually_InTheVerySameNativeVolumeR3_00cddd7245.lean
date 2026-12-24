import C30RTod5TheOriginalWeakStationaryTestKeepsItsUnweightedPairedFluxOnTheTwoActualAdditionalCartesianAnnuliR3
import C30RTod5TheExactlyStaticPartOfThePhysicalOuterCapCanHaveNoNegativeOldGraphEnergyInAnyActualStationaryChartR2

namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Matrix
open Tod3.SpinClifford Tod3.SpinWeak Tod3.StationaryTransform Tod3.ChartCovariance
open scoped Topology Manifold ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

variable {X:Type*}[TopologicalSpace X][ChartedSpace SpaceModel X]
 [IsManifold CutModel ∞ X][T2Space X][MeasurableSpace X][BorelSpace X]
 [Nonempty X][SecondCountableTopology X][CompactSpace X][PreconnectedSpace X]

set_option maxHeartbeats 0 in
/-- In every true chart at a static point, the same old maximal
solution's weak self-testing pairing is nonnegative on its original
volume. The fixed true solution and its derivatives are not changed. -/
theorem c30rTod5_the_static_region_pays_the_nonnegative_flux_of_the_same_actual_old_maximal_graph_in_its_existing_atlas
    (A:ActualSpatialMetricAtlas X)[IsFiniteMeasure A.volume]
    (D:ActualFillingNativeADMAtlas A)(s:ℝ)(u:X→ℝ)
    (U:ContMDiff CutModel RModel ∞ u)
    (he:∀x,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart x).symm (A.chart x).target)
    (P:D.pressureAdmissible s u)(zero:actualFillingCompactADMPhysicalResidual A D s u=0)
    (x p:X)(hx:x∈(A.chart p).source):
    let R:=D.registerSameHeight s u
      (fun q=>(contMDiffOn_iff_contDiffOn.mp (U.comp_contMDiffOn (he q))).of_le (by simp)) P
    let flux:=∑ i:Ix3,
      chartDirectional (endUnitAxis i) (u∘(A.chart x).symm) (A.chart x x)*
        R.current.field x (A.chart x x) i
    let z:=actualFillingNativeADMRead p ((A.chart p) x)
    let G:=D.metricAt s p
    (G z).det<0→(G z).transpose=G z→((G z)⁻¹) 0 0<0→
    (∃L:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀a b,actualFillingPair4 (G z) a b=graphMinkowskiPair (L a) (L b))→
    (∀i:Ix3,G z i.succ 0=0)→0≤flux:=by
  intro R flux z G neg sym temporal rep mix
  obtain ⟨L,leg⟩:=rep
  obtain ⟨_,_,read,_⟩:=
    c30rTod5_the_actual_maximal_graph_on_its_closed_filling_owns_its_padded_end_tests_and_the_same_continuous_flux_in_every_original_chart
      A D s u u U U he P zero 1 (fun _=>Or.inr Filter.EventuallyEq.rfl)
  let y:=(A.chart p) x
  let v:SpaceModel:=WithLp.toLp 2 (fun i:Ix3=>chartDirectional (endUnitAxis i) (u∘(A.chart p).symm) y)
  have r(i:Ix3):actualFillingNativeGraphSlope A u p z i=v i:=by
    unfold actualFillingNativeGraphSlope chartDirectional
    change fderiv ℝ (u∘(A.chart p).symm) ((actualAxisRepack (actualAxisRepack.symm (0,y))).2)
      (endUnitAxis i)=_
    rw [ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have a:stationaryGraphSpatialFlux G (actualFillingNativeGraphSlope A u p) z=
      stationaryGraphSpatialFlux G (actualOuterSlopeChord v 1) z:=by
    funext i
    unfold stationaryGraphSpatialFlux stationaryGraphNormalCoord stationaryGraphPressure
    simp only [r,actualOuterSlopeChord,one_mul]
  have Beq:flux=actualOuterPhysicalFluxPair G z v v 1/actualHorizontalChartDensity (A.metric p) y:=by
    rw [show flux=_ from read p x hx]
    congr 1
    unfold actualOuterPhysicalFluxPair
    apply Finset.sum_congr rfl
    intro i _
    change v i*stationaryGraphSpatialFlux G (actualFillingNativeGraphSlope A u p) z i=_
    rw [a,mul_comm]
  have F:=(c30rTod5_the_real_static_outer_model_automatically_pays_the_nonnegative_weak_pairing_of_its_original_solved_height
    G z v neg sym temporal L leg mix).2.2
  rw [Beq]
  exact div_nonneg F (Real.sqrt_nonneg _)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_static_region_pays_the_nonnegative_flux_of_the_same_actual_old_maximal_graph_in_its_existing_atlas
