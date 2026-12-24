import TOD2_REALIZATION_KN_ACTUAL_OPEN_OBSERVATIONS_DETECT_SMOOTH_MAP

/-! The physical observation criterion is local on any actual open
domain. This pays the native smoothness of partial collar maps
without extending a map across a pole or its positive root band. -/
namespace EMClassification.KNConverse
open Set Function TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem kn_actual_native_smoothOn_from_same_five_observations
    {E H M:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] (I:ModelWithCorners ℝ E H)
    (U:Opens ℝ) (f:M→KNTrueOpenProduct U) (O:Set M) (Op:IsOpen O) (F:ContinuousOn f O) :
    let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct U) := knActualCarrierCharts U
    let _ : ChartedSpace SpaceTimeModel (KNTrueOpenProduct U) :=
      actualLinearReceivingChartedSpace knProductToPublishedModel
    (∀i:Fin 5,ContMDiffOn I RModel ∞ (knGenuineProductObservations U i∘f) O) →
      ContMDiffOn I STModel ∞ f O := by
  let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct U) := knActualCarrierCharts U
  let _ : ChartedSpace SpaceTimeModel (KNTrueOpenProduct U) :=
    actualLinearReceivingChartedSpace knProductToPublishedModel
  change (∀i:Fin 5,ContMDiffOn I RModel ∞ (knGenuineProductObservations U i∘f) O) →
    ContMDiffOn I STModel ∞ f O
  intro D p P
  have pO:=Op.mem_nhds P
  apply ContMDiffAt.contMDiffWithinAt
  apply contMDiffAt_iff_target.mpr
  refine ⟨F.continuousAt pO,?_⟩
  obtain ⟨j,b,_H,X⟩:=knActualProduct_chart_reads_original_tuple U (f p)
  let σ:ℝ:=if b then 1 else -1
  let J:=knActualCyclicPoleMove j
  let a:=knGenuineProductObservations U
  let r:M→KNFourProductModel:=fun z=>(a 0 (f z),a 1 (f z),
    a (J 0).succ.succ (f z),σ*a (J 1).succ.succ (f z))
  have S : ContMDiffOn I RModel ∞ (fun z=>σ*a (J 1).succ.succ (f z)) O :=
    (show ContMDiffOn I RModel ∞ (fun _:M=>σ) O from contMDiffOn_const).smul (D (J 1).succ.succ)
  have R : ContMDiffOn I (modelWithCornersSelf ℝ KNFourProductModel) ∞ r O :=
    (D 0).prodMk_space ((D 1).prodMk_space ((D (J 0).succ.succ).prodMk_space S))
  have L : ContMDiff (modelWithCornersSelf ℝ KNFourProductModel) STModel ∞
      knProductToPublishedModel := knProductToPublishedModel.contDiff.contMDiff
  have read : ((extChartAt STModel (f p))∘f)=knProductToPublishedModel∘r := by
    funext z
    change knProductToPublishedModel (chartAt KNFourProductModel (f p) (f z))=knProductToPublishedModel (r z)
    exact congrArg (fun x:KNFourProductModel=>knProductToPublishedModel x) (X (f z))
  rw [read]
  exact L.contMDiffAt.comp p ((R p P).contMDiffAt pO)

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_native_smoothOn_from_same_five_observations
