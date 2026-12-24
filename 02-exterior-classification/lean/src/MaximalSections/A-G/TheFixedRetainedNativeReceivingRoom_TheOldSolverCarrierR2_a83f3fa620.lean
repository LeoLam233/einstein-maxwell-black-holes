import C30RTod5EveryLiteralOriginalCompactTubeEntersBothActualNativeFillingCopiesInAllItsOwnChartsR3
import C30RTod5TheActualFixedComparisonHeightHasOneContinuousPhysicalAngleR3

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix
open Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

/-- Open identification in a fixed original receiving chart.
The actual old page and the chosen solver chart are named as
maps. The comparison functions agree on the original points
and all true affine times, not merely at the center of a
moving native chart. -/
theorem c30rTod5_the_exact_same_original_point_chart_and_old_page_reader_carry_the_whole_true_metric_and_temporal_scalar_on_a_fixed_open_receiving_room
    {Q D:Type*}[TopologicalSpace Q][TopologicalSpace D][ChartedSpace SpaceModel Q]
    [IsManifold CutModel ∞ Q]
    (P:OpenPartialHomeomorph Q D)(C:OpenPartialHomeomorph D SpaceModel)(p:Q)
    (O:Set SpaceModel)(Oo:IsOpen O)(Oe:O⊆(extChartAt CutModel p).target)
    (G G₀:Cov2)(H:D→ℝ)(h:Q→ℝ)(c:ℝ)
    (physical:∀y∈O,
      let q:=(extChartAt CutModel p).symm y
      P q∈C.source ∧ C (P q)=y ∧ H (P q)=h q ∧
      ∀t:ℝ,G (actualAxisRepack.symm (t,y))=G₀ (actualAxisRepack.symm (t,y))):
    let U:={z:SpaceTimeModel|(actualAxisRepack z).2∈O}
    O⊆C.target ∧
    IsOpen U ∧ EqOn G G₀ U ∧
    EqOn (c30rTod5TrueComparisonClock (H∘C.symm) c)
      (c30rTod5TrueComparisonClock (h∘(extChartAt CutModel p).symm) c) U:=by
  intro U
  let e:=extChartAt CutModel p
  have recv(y:SpaceModel)(Y:y∈O):y∈C.target ∧ C.symm y=P (e.symm y):=by
    obtain ⟨src,read,_,_⟩:=physical y Y
    refine ⟨read ▸ C.map_source src,?_⟩
    exact (congrArg C.symm read.symm).trans (C.left_inv src)
  refine ⟨fun y Y=>(recv y Y).1,Oo.preimage (continuous_snd.comp actualAxisRepack.continuous),?_,?_⟩
  · intro z Z
    let u:=actualAxisRepack z
    have s:= (physical u.2 Z).2.2.2 u.1
    change G (actualAxisRepack.symm (u.1,u.2))=G₀ (actualAxisRepack.symm (u.1,u.2)) at s
    rwa [Prod.mk.eta,ContinuousLinearEquiv.symm_apply_apply] at s
  · intro z Z
    let y:=(actualAxisRepack z).2
    have w:H (C.symm y)=h (e.symm y):=(congrArg H (recv y Z).2).trans (physical y Z).2.2.1
    change axisRead 0 z-H (C.symm y)+c=axisRead 0 z-h (e.symm y)+c
    rw [w]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_exact_same_original_point_chart_and_old_page_reader_carry_the_whole_true_metric_and_temporal_scalar_on_a_fixed_open_receiving_room
