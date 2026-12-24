import C30RTod5SharpContactContinuationR2
import C30RTod5ActualOldGraphGeometryR8

namespace EMClassification.Tod4
open Set Filter Function Matrix MeasureTheory
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.SwitchedFlux
open scoped Topology ContDiff Manifold BoundedContinuousFunction BigOperators
noncomputable section

variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B] [IsManifold CutModel ∞ B]

/-- The seed for the second continuation is the same normalized old
maximal height. Check equality only in the actual open filled chart
targets. The local original fluxes agree on these entire targets,
so their derivatives and global unprojected residual agree.
The native representations may differ away from those targets. -/
theorem c30rTod5_the_actual_original_height_at_full_old_shift_is_the_same_sharp_seed_at_one_on_the_same_filling
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A)
    (F : C30RTod5ActualSameFillingSharpFamily A) (x₀ : B) (u : B→ᵇℝ)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (sm : ContMDiff CutModel RModel ∞ (u:B→ℝ)) (zero : u x₀=0)
    (P : D.pressureAdmissible 1 u) (eq : actualFillingCompactADMPhysicalResidual A D 1 u=0)
    (same : ∀ p y,y∈(A.chart p).target→F.G 1 p y=D.metricAt 1 p (actualFillingNativeADMRead p y)) :
    C30RTod5ActualNormalizedSharpZero F x₀ 1 u := by
  let E := F.nativeSharp 1
  let r (p : B) (y : SpaceModel) := actualFillingNativeADMRead p y
  have S (p : B) (y : SpaceModel) (Y : y∈(A.chart p).target) :
      E.metricAt 0 p (r p y)=D.metricAt 1 p (r p y) :=
    (F.nativeSharpReadsAllOriginalMetricSlots 1 0 p y).trans (same p y Y)
  have UC (p : B) : ContDiffOn ℝ 2 (u∘(A.chart p).symm) (A.chart p).target :=
    (contMDiffOn_iff_contDiffOn.mp (sm.comp_contMDiffOn (he p))).of_le (by simp)
  have PE : E.pressureAdmissible 0 u := by
    intro p y Y
    change 0<stationaryGraphPressure (E.metricAt 0 p) (actualFillingNativeGraphSlope A u p) (r p y)
    unfold stationaryGraphPressure
    rw [S p y Y]
    exact P p y Y
  have flux (p : B) (i : Ix3) (z : SpaceModel) (Z : z∈(A.chart p).target) :
      let w := (u:B→ℝ)∘(A.chart p).symm
      let J := actualGraphFullJetDisplay w
      (actualGraphVerticalFrozenJetFlux (E.metricAt 0 p) i.succ∘J) z =
        (actualGraphVerticalFrozenJetFlux (D.metricAt 1 p) i.succ∘J) z := by
    intro w J
    let W := (J z).2.2
    change actualGraphVerticalFrozenJetFlux (E.metricAt 0 p) i.succ (z,w z,W)=
      actualGraphVerticalFrozenJetFlux (D.metricAt 1 p) i.succ (z,w z,W)
    rw [actualFilling_native_ADM_frozen_flux_is_exactly_independent_of_its_true_height A E 0 p i.succ z W (w z) 0,
      actualFilling_native_ADM_frozen_flux_is_exactly_independent_of_its_true_height A D 1 p i.succ z W (w z) 0,
      ←actualGraph_frozen_jet_flux_same_true_regraph_slope (E.metricAt 0 p) w i.succ z 0,
      ←actualGraph_frozen_jet_flux_same_true_regraph_slope (D.metricAt 1 p) w i.succ z 0]
    unfold actualGraphVerticalPhysicalFlux stationaryGraphNormalCoord stationaryGraphPressure chartVolumeDensity
    have M : E.metricAt 0 p (actualAxisRepack.symm (0,z))=
        D.metricAt 1 p (actualAxisRepack.symm (0,z)) := S p z Z
    rw [M]
  have ens : actualFillingCompactADMPhysicalResidual A E 0 u=0 := by
    funext x
    let y := A.chart x x
    let w := (u:B→ℝ)∘(A.chart x).symm
    let J := actualGraphFullJetDisplay w
    have Y : y∈(A.chart x).target := (A.chart x).map_source (A.memSource x)
    have H (i : Ix3) :
      (actualGraphVerticalFrozenJetFlux (E.metricAt 0 x) i.succ∘J)=ᶠ[𝓝 y]
        (actualGraphVerticalFrozenJetFlux (D.metricAt 1 x) i.succ∘J) :=
      ((A.chart x).open_target.eventually_mem Y).mono (fun z Z=>flux x i z Z)
    have d (i : Ix3) :
        chartDirectional (endUnitAxis i) (actualGraphVerticalFrozenJetFlux (E.metricAt 0 x) i.succ∘J) y =
        chartDirectional (endUnitAxis i) (actualGraphVerticalFrozenJetFlux (D.metricAt 1 x) i.succ∘J) y := by
      unfold chartDirectional
      rw [(H i).fderiv_eq]
    have readE := c30rLead14_stationary_full_jet_divergence_reads_the_same_compact_ADM_residual A E 0 u UC PE x x (A.memSource x)
    have readD := c30rLead14_stationary_full_jet_divergence_reads_the_same_compact_ADM_residual A D 1 u UC P x x (A.memSource x)
    change actualFillingCompactADMPhysicalResidual A E 0 u x=
      (∑ i : Ix3,chartDirectional (endUnitAxis i) (actualGraphVerticalFrozenJetFlux (E.metricAt 0 x) i.succ∘J) y) /
        actualHorizontalChartDensity (A.metric x) y at readE
    change actualFillingCompactADMPhysicalResidual A D 1 u x=
      (∑ i : Ix3,chartDirectional (endUnitAxis i) (actualGraphVerticalFrozenJetFlux (D.metricAt 1 x) i.succ∘J) y) /
        actualHorizontalChartDensity (A.metric x) y at readD
    calc
      actualFillingCompactADMPhysicalResidual A E 0 u x = _ := readE
      _ = _ := congrArg (fun Z : ℝ=>Z/actualHorizontalChartDensity (A.metric x) y)
        (Finset.sum_congr rfl (fun i _=>d i))
      _ = actualFillingCompactADMPhysicalResidual A D 1 u x := readD.symm
      _ = 0 := congrFun eq x
  exact ⟨sm,zero,PE,ens⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_actual_original_height_at_full_old_shift_is_the_same_sharp_seed_at_one_on_the_same_filling
