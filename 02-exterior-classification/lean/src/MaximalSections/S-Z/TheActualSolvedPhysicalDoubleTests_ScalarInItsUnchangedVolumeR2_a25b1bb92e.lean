import C30RTod5TheActualClosedFillingMaximalGraphIsUniqueUpToItsOwnAdditiveHeightR5

namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SwitchedFlux Tod3.RestHarmonic Tod3.StationaryTransform Tod3.SpinWeak
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction
noncomputable section
set_option autoImplicit false

variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B]
  [T2Space B] [CompactSpace B] [PreconnectedSpace B] [IsManifold CutModel ∞ B]

/-- The exact solved height is tested against any genuine smooth
scalar on the same actual double. The product current is integrated
against the same fixed positive physical measure, and its density
reads the original stationary graph flux in every physical chart. -/
theorem c30rTod5_the_actual_solved_filled_maximal_graph_has_the_genuine_global_weak_test_in_its_same_original_physical_volume
    (A : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume]
    (D : ActualFillingNativeADMAtlas A) (s : ℝ) (u χ : B→ℝ)
    (U : ContMDiff CutModel RModel ∞ u) (C : ContMDiff CutModel RModel ∞ χ)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (P : D.pressureAdmissible s u) (Z : actualFillingCompactADMPhysicalResidual A D s u=0) :
    ∃ F:B→ℝ,Integrable F A.volume ∧ (∫ x,F x ∂A.volume)=0 ∧
      ∀ p x,x∈(A.chart p).source→
        let y:=(A.chart p) x
        let z:=actualFillingNativeADMRead p y
        let G:=D.metricAt s p
        let a:=actualFillingNativeGraphSlope A u p
        F x=(∑ i:Ix3,chartDirectional (endUnitAxis i) (χ∘(A.chart p).symm) y*
          stationaryGraphSpatialFlux G a z i)/actualHorizontalChartDensity (A.metric p) y:=by
  have uC (p:B):ContDiffOn ℝ 2 (u∘(A.chart p).symm) (A.chart p).target:=
    (contMDiffOn_iff_contDiffOn.mp (U.comp_contMDiffOn (he p))).of_le (by simp)
  let R:=D.registerSameHeight s u uC P
  let J:=R.current.cutoff he χ C
  have RR:R.residual=0:=
    (c30rLead14_registered_maximal_residual_is_the_same_real_compact_ADM_residual A D R s u rfl rfl rfl).trans Z
  obtain ⟨fit,zero⟩:=actualFilling_physical_C1_current_same_fixed_mean_zero A J he
  refine ⟨J.samePhysicalDiv,fit,zero,?_⟩
  intro p x X y z G a
  have yy:y∈(A.chart p).target:=(A.chart p).map_source X
  have z₁:R.current.writtenDiv p y=0:=
    (R.current.same_written_div_on_overlap x p x ⟨A.memSource x,X⟩).symm.trans (congrFun RR x)
  change J.writtenDiv x (A.chart x x)=_
  rw [J.same_written_div_on_overlap x p x ⟨A.memSource x,X⟩,
    R.current.cutoff_same_written_product he χ C p y yy,z₁,mul_zero,zero_add]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  change chartDirectional (endUnitAxis i) (χ∘(A.chart p).symm) y*
    (stationaryGraphSpatialFlux G a z i/actualHorizontalChartDensity (A.metric p) y)=_
  exact (mul_div_assoc _ _ _).symm

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_solved_filled_maximal_graph_has_the_genuine_global_weak_test_in_its_same_original_physical_volume
