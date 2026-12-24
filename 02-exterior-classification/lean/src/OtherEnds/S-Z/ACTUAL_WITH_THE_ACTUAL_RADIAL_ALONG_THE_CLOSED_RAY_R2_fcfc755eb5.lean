import TOD6_OTHER_END_ACTUAL_THE_VERY_SAME_ORIGINAL_MARKED_GENERATOR_NONAFFINITY_IS_THE_COVARIANT_TIME_RATE_OF_ITS_PARALLEL_NULL_VECTOR_AT_EVERY_POINT_OF_AN_ACTUAL_PHYSICAL_FIRST_SCREEN_DISK_R3
import TOD6_OTHER_END_ACTUAL_THE_COVARIANT_TIME_RATE_ON_THE_ACTUAL_RADIAL_DISK_ROLLS_BACK_FROM_ITS_AFFINE_GRAPH_NORMALIZATION_TO_THE_SAME_ORIGINAL_COORDINATE_METRIC_AT_EVERY_DISPLACED_POINT_R2
import TOD6_OTHER_END_ACTUAL_THE_PHYSICAL_OBSERVER_NONAFFINITY_READ_FROM_THE_DIAGONAL_COVECTOR_JET_OF_ONE_COMPACT_ORIGINAL_MARKED_PHASE_SET_HAS_ONE_ABSOLUTE_BOUND_IN_ALL_GENUINE_CHARTS_R2
open Set Filter Function Metric MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 6800
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
theorem ClassificationInput.other_end_actual_on_one_true_radial_strip_in_any_selected_original_chart_the_parallel_null_has_its_same_base_nonaffinity_at_every_radius
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (o:SpaceTimeModel) (T:SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (γ:ℝ→M) (L:(q:M)→TVec q) (E:Fin 2→ℝ→SpaceTimeModel) (lam:(q:M)→TVec q→L[ℝ]ℝ)
    (w:(t:ℝ)→TVec (γ t)) (hp:γ 0∈(extChartAt STModel p).source)
    (hJ:let Z:=writtenOriginalMarkedFrame γ L E p
      let C:=originalMarkedFrameField (coordTensor H.g p) (horizonFrameWrittenCovector lam p)
      HasDerivAt Z (C (Z 0)) 0)
    (hStrip:∀ᶠ t:ℝ in 𝓝 0,H.OwnsClosedPhysicalRadialStripAt p o T (γ t) (w t) (L (γ t))) :
    let e:=extChartAt STModel p
    let F:=fun q:ℝ×ℝ => H.actualExpBase (γ q.1,q.2 • w q.1)
    let K:=fun q:ℝ×ℝ => (H.generatorActualTransportEnd ((γ q.1,q.2 • w q.1),L (γ q.1))).2
    let J:=fun q:ℝ×ℝ => e (F q)
    let V:=fun q:ℝ×ℝ => chartForward p (F q) (K q)
    let κ:=H.realOrdinaryKappaRead lam p (γ 0) (L (γ 0))
    (∀ r∈Icc (0:ℝ) 1,ContDiffAt ℝ (1+1) J (0,r) ∧ ContDiffAt ℝ (1+1) V (0,r)) →
    (∀ r∈Icc (0:ℝ) 1,MDifferentiableAt RModel STModel (fun s:ℝ => F (s,r)) 0 ∧
      ∃ b:ℝ,mfderiv RModel STModel (fun s:ℝ => F (s,r)) 0 (1:ℝ)=b • K (0,r)) →
    ∀ r∈Icc (0:ℝ) 1,F (0,r)∈e.source ∧ normCutPullNabla (coordTensor H.g p) J V (0,r) (1,0)=κ • V (0,r):=by
  dsimp only
  intro hJets hTime
  let e:=extChartAt STModel p
  let Z:=writtenOriginalMarkedFrame γ L E p
  let C:=originalMarkedFrameField (coordTensor H.g p) (horizonFrameWrittenCovector lam p)
  let k:=chartForward p (γ 0) (L (γ 0))
  let κ:=H.realOrdinaryKappaRead lam p (γ 0) (L (γ 0))
  let F:=fun q:ℝ×ℝ => H.actualExpBase (γ q.1,q.2 • w q.1)
  let K:=fun q:ℝ×ℝ => (H.generatorActualTransportEnd ((γ q.1,q.2 • w q.1),L (γ q.1))).2
  let j:=fun q:ℝ×ℝ => T.symm (e (F q)-o)
  let Y:=fun q:ℝ×ℝ => T.symm (chartForward p (F q) (K q))
  let G:=nullFluxBoxMetric (coordTensor H.g p) o T
  let O:=(fun x:SpaceTimeModel => o+T x) ⁻¹' e.target
  have hAt (r:ℝ) (hr:r∈Icc (0:ℝ) 1) : ContDiffAt ℝ (1+1) j (0,r) ∧ ContDiffAt ℝ (1+1) Y (0,r):=by
    obtain ⟨hX,hV⟩:=hJets r hr
    exact ⟨T.symm.toContinuousLinearMap.contDiff.contDiffAt.comp (f:=fun q:ℝ×ℝ => e (F q)-o) (0,r) (hX.sub contDiffAt_const),
      T.symm.toContinuousLinearMap.contDiff.contDiffAt.comp (f:=fun q:ℝ×ℝ => chartForward p (F q) (K q)) (0,r) hV⟩
  obtain ⟨c₀,V₀,hc₀,_,hOriginal⟩:=hStrip.self_of_nhds
  have hSource (r:ℝ) (hr:r∈Icc (0:ℝ) 1):F (0,r)∈e.source:=(hOriginal r hr).2.2.1
  have hO (r:ℝ) (hr:r∈Icc (0:ℝ) 1):j (0,r)∈O:=(congrArg (fun x:SpaceTimeModel => x∈O) (hOriginal r hr).1).mp (hc₀ r hr).1
  have hOpen:IsOpen O:=(isOpen_extChartAt_target p).preimage (continuous_const.add T.continuous)
  have hG (r:ℝ) (hr:r∈Icc (0:ℝ) 1):∀ᶠ u:SpaceTimeModel in 𝓝 (j (0,r)),MetricConnectionAt G u:=by
    filter_upwards [hOpen.mem_nhds (hO r hr)] with u hu
    exact (H.actual_horizon_affine_connection_and_jet p o T hu).1
  have hRead:∀ᶠ t:ℝ in 𝓝 0,∃ c:ℝ→GeodesicState,∃ V:ℝ→SpaceTimeModel,TrueGeodesicArc G O c (Icc (0:ℝ) 1) ∧ ParallelAlong G c V ∧
      ∀ r∈Icc (0:ℝ) 1,(c r).1=j (t,r) ∧ V r=Y (t,r) ∧ ∀ α β:ℝ,chartR G (c r).1 (c r).2 (α • V r) (β • V r)=0:=by
    filter_upwards [hStrip] with t ht
    obtain ⟨c,V,hc,hV,h⟩:=ht
    exact ⟨c,V,hc,hV,fun r hr => ⟨(h r hr).1,(h r hr).2.1,(h r hr).2.2.2⟩⟩
  have hClock (r:ℝ) (hr:r∈Icc (0:ℝ) 1):∃ b:ℝ,fderiv ℝ j (0,r) (1,0)=b • Y (0,r):=by
    obtain ⟨hDF,b,heq⟩:=hTime r hr
    exact ⟨b,other_end_actual_written_affine_radial_clock_at_any_radius_is_the_same_multiple_of_its_physical_parallel_null_vector p o T F K 0 r b (hSource r hr) hDF heq ((hAt r hr).1.differentiableAt (by norm_num))⟩
  let d:=(C (Z 0)).1.2
  have hD:HasDerivAt Z (C (Z 0)) 0:=hJ
  let fst₁:=ContinuousLinearMap.fst ℝ GeodesicState (SpaceTimeModel×SpaceTimeModel)
  let fst₂:=ContinuousLinearMap.fst ℝ SpaceTimeModel SpaceTimeModel
  let snd₂:=ContinuousLinearMap.snd ℝ SpaceTimeModel SpaceTimeModel
  have hV0:HasDerivAt (fun t:ℝ => e (γ t)) k 0:=(fst₂.comp fst₁).hasFDerivAt.comp_hasDerivAt 0 hD
  have hD0:HasDerivAt (fun t:ℝ => chartForward p (γ t) (L (γ t))) d 0:=(snd₂.comp fst₁).hasFDerivAt.comp_hasDerivAt 0 hD
  have hRate:d+chartGamma (coordTensor H.g p) (e (γ 0)) k k=κ • k:=sub_add_cancel _ _
  have hZero:=H.other_end_actual_original_radial_commutator_initial_value_uses_only_the_genuine_physical_clock_rate_of_the_same_generator
    p o T γ (fun t => L (γ t)) w κ d hp hV0 hD0 hRate
    ((hAt 0 ⟨le_rfl,zero_le_one⟩).1.differentiableAt (by norm_num)) ((hAt 0 ⟨le_rfl,zero_le_one⟩).2.differentiableAt (by norm_num))
  have hk:=other_end_actual_true_radial_speed_curvature_and_native_radical_clock_force_the_same_central_kappa_on_the_entire_disk
    G (O:=O) j Y 0 κ hG (fun r hr => (hAt r hr).1) (fun r hr => (hAt r hr).2) hRead hClock hZero
  intro r hr
  have hs:=hSource r hr
  obtain ⟨h1,h2⟩:=hJets r hr
  exact ⟨hs,H.other_end_actual_normalized_covariant_rate_at_all_displaced_points_rolls_back_to_the_same_original_chart_metric
    p o T (fun q:ℝ×ℝ => e (F q)) (fun q:ℝ×ℝ => chartForward p (F q) (K q)) (0,r) (1,0) κ (e.map_source hs)
    (h1.differentiableAt (by norm_num)) (h2.differentiableAt (by norm_num)) (hk r hr)⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_on_one_true_radial_strip_in_any_selected_original_chart_the_parallel_null_has_its_same_base_nonaffinity_at_every_radius
