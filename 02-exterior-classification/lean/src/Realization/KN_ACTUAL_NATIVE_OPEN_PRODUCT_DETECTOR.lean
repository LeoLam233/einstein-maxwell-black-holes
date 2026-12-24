import TOD2_REALIZATION_KN_ACTUAL_NATIVE_OPEN_PRODUCT_OBSERVABLES
import Mathlib.Geometry.Manifold.Algebra.SMul

/-! The genuine product projections also detect smooth maps into the
published exterior atlas. The actual signed hemisphere chart reads
precisely three of the scalar coordinates, at every pole. -/
namespace EMClassification.KNConverse
open Set Function Filter TopologicalSpace
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false

theorem kn_actual_smooth_into_open_product_from_same_five_observations
    {E H M:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] (I:ModelWithCorners ℝ E H)
    (U:Opens ℝ) (f:M→KNTrueOpenProduct U) (F:Continuous f) :
    let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct U) := knActualCarrierCharts U
    let _ : ChartedSpace SpaceTimeModel (KNTrueOpenProduct U) :=
      actualLinearReceivingChartedSpace knProductToPublishedModel
    (∀i:Fin 5,ContMDiff I RModel ∞ (knGenuineProductObservations U i∘f)) →
      ContMDiff I STModel ∞ f := by
  let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct U) := knActualCarrierCharts U
  let _ : ChartedSpace SpaceTimeModel (KNTrueOpenProduct U) :=
    actualLinearReceivingChartedSpace knProductToPublishedModel
  change (∀i:Fin 5,ContMDiff I RModel ∞ (knGenuineProductObservations U i∘f)) →
    ContMDiff I STModel ∞ f
  intro D p
  apply contMDiffAt_iff_target.mpr
  refine ⟨F.continuousAt,?_⟩
  obtain ⟨j,b,_H,E⟩:=knActualProduct_chart_reads_original_tuple U (f p)
  let σ:ℝ:=if b then 1 else -1
  let J:=knActualCyclicPoleMove j
  let a:=knGenuineProductObservations U
  let r:M→KNFourProductModel:=fun z=>(a 0 (f z),a 1 (f z),
    a (J 0).succ.succ (f z),σ*a (J 1).succ.succ (f z))
  have S : ContMDiff I RModel ∞ (fun z=>σ*a (J 1).succ.succ (f z)) :=
    (show ContMDiff I RModel ∞ (fun _:M=>σ) from contMDiff_const).smul (D (J 1).succ.succ)
  have R : ContMDiff I (modelWithCornersSelf ℝ KNFourProductModel) ∞ r :=
    (D 0).prodMk_space ((D 1).prodMk_space ((D (J 0).succ.succ).prodMk_space S))
  have L : ContMDiff (modelWithCornersSelf ℝ KNFourProductModel) STModel ∞
      knProductToPublishedModel := knProductToPublishedModel.contDiff.contMDiff
  have read : ((extChartAt STModel (f p))∘f)=knProductToPublishedModel∘r := by
    funext z
    change knProductToPublishedModel (chartAt KNFourProductModel (f p) (f z))=knProductToPublishedModel (r z)
    exact congrArg (fun x:KNFourProductModel=>knProductToPublishedModel x) (E (f z))
  rw [read]
  exact (L.comp R).contMDiffAt

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_smooth_into_open_product_from_same_five_observations
