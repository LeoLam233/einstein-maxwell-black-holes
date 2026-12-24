import TOD6_OTHER_END_ACTUAL_THE_REAL_MARKED_ORBIT_IS_SMOOTH_TO_EVERY_ORDER_IN_ORIGINAL_TIME_IN_ALL_ITS_PHYSICAL_CHARTS_FROM_THE_ACTUAL_AUTONOMOUS_EQUATION_ITSELF_R2
import TOD6_OTHER_END_ACTUAL_THE_NATIVE_TWO_STAGE_SCREEN_TUBE_FROM_ITS_ACTUAL_EXPONENTIAL_PARALLEL_GENERATOR_TRUE_SPATIAL_COLUMNS_AND_CANONICAL_NULL_TRANSVERSE_IS_JOINTLY_SMOOTH_AT_EVERY_INCOMING_FRAME_R5
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

def genuineScreenDiskLaunch (u v:SpaceTimeModel):(ℝ×ℝ)→L[ℝ]SpaceTimeModel:=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight u+(ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v

def ClassificationInput.originalMarkedOrbitDisk (H:ClassificationInput (M:=M) (S:=S))
    (γ:ℝ→M) (E:Fin 2→ℝ→SpaceTimeModel) (w:ℝ×ℝ) (t:ℝ):M :=
  H.actualExpBase (γ t,genuineScreenDiskLaunch (E 0 t) (E 1 t) w)

def ClassificationInput.originalMarkedOrbitRadial (H:ClassificationInput (M:=M) (S:=S))
    (γ:ℝ→M) (L:(q:M)→TVec q) (E:Fin 2→ℝ→SpaceTimeModel) (r:(ℝ×ℝ)×ℝ):SpaceTimeModel :=
  (H.generatorActualTransportEnd ((γ r.2,genuineScreenDiskLaunch (E 0 r.2) (E 1 r.2) r.1),L (γ r.2))).2

def ClassificationInput.originalMarkedOrbitTransverse (H:ClassificationInput (M:=M) (S:=S))
    (γ:ℝ→M) (L W:(q:M)→TVec q) (E:Fin 2→ℝ→SpaceTimeModel) (r:(ℝ×ℝ)×ℝ):SpaceTimeModel :=
  let F:=fun w:ℝ×ℝ => H.originalMarkedOrbitDisk γ E w r.2
  let X:=mfderiv 𝓘(ℝ,ℝ×ℝ) STModel F r.1
  H.originalHorizonPhysicalTransverse (F r.1) (H.originalMarkedOrbitRadial γ L E r) (X (1,0)) (X (0,1)) (W (F r.1))

def ClassificationInput.originalMarkedOrbitTube (H:ClassificationInput (M:=M) (S:=S))
    (γ:ℝ→M) (L W:(q:M)→TVec q) (E:Fin 2→ℝ→SpaceTimeModel) (v:ℝ×((ℝ×ℝ)×ℝ)):M :=
  H.actualExpBase (H.originalMarkedOrbitDisk γ E v.2.1 v.2.2,v.1 • H.originalMarkedOrbitTransverse γ L W E v.2)

/-- This is genuine smoothness in the three types of original input
variables, not just smoothness of the scene with respect to time. -/
theorem ClassificationInput.other_end_actual_native_double_exponential_over_its_true_marked_orbit_is_smooth_in_generator_time_both_disk_variables_and_height
    (H:ClassificationInput (M:=M) (S:=S)) (γ:ℝ→M) (hγ:Continuous γ) (L W:(q:M)→TVec q) (E:Fin 2→ℝ→SpaceTimeModel)
    (p:M) (s:ℝ) (hs:γ s∈(extChartAt STModel p).source)
    (hW:∀ y∈(extChartAt STModel p).target,ContDiffAt ℝ ∞ (writtenTime W p) y)
    (hPair:H.g (γ s) (L (γ s)) (W (γ s))≠0)
    (hGram:horizonScreenGramDet (H.g (γ s)) (E 0 s) (E 1 s)≠0)
    (hJ:∀ t:ℝ,γ t∈(extChartAt STModel p).source →
      let Z:=writtenOriginalMarkedFrame γ L E p
      let G:=originalMarkedFrameField (coordTensor H.g p) (horizonFrameWrittenCovector (fun q:M => -(H.g q (W q))) p)
      HasDerivAt Z (G (Z t)) t ∧ ContDiffAt ℝ ∞ G (Z t)) :
    let e:=extChartAt STModel p
    let F:=H.originalMarkedOrbitDisk γ E
    let N:=H.originalMarkedOrbitTransverse γ L W E
    let Ψ:=H.originalMarkedOrbitTube γ L W E
    Ψ (0,(0,s))=γ s ∧ (∀ᶠ v in 𝓝 ((0:ℝ),((0:ℝ×ℝ),s)),F v.2.1 v.2.2∈e.source ∧ Ψ v∈e.source) ∧
      ContDiffAt ℝ ∞ (e ∘ Ψ) (0,(0,s)) ∧
      ContDiffAt ℝ ∞ (fun r:(ℝ×ℝ)×ℝ => chartForward p (F r.1 r.2) (N r)) (0,s) := by
  let D:=fun t:ℝ => genuineScreenDiskLaunch (E 0 t) (E 1 t)
  let Z:=writtenOriginalMarkedFrame γ L E p
  have hZ:ContDiffAt ℝ ∞ Z s:=H.other_end_actual_owned_real_generator_and_both_screen_slots_are_jointly_smooth_in_original_time_on_each_true_chart
    γ hγ L E (fun q:M => -(H.g q (W q))) p s hs hJ
  let f:=ContinuousLinearMap.fst ℝ ℝ ℝ
  let g:=ContinuousLinearMap.snd ℝ ℝ ℝ
  let U:=ContinuousLinearMap.smulRightL ℝ (ℝ×ℝ) SpaceTimeModel
  have hD:ContDiffAt ℝ ∞ (fun t:ℝ => (chartForward p (γ t)).comp (D t)) s:=by
    have hA:ContDiffAt ℝ ∞ (fun t:ℝ => (U f) (Z t).2.1) s:=(U f).contDiff.contDiffAt.comp (f:=fun t:ℝ => (Z t).2.1) s hZ.snd.fst
    have hB:ContDiffAt ℝ ∞ (fun t:ℝ => (U g) (Z t).2.2) s:=(U g).contDiff.contDiffAt.comp (f:=fun t:ℝ => (Z t).2.2) s hZ.snd.snd
    apply (hA.add hB).congr_of_eventuallyEq
    filter_upwards [] with t
    apply ContinuousLinearMap.ext
    intro v
    let A:SpaceTimeModel→L[ℝ]SpaceTimeModel:=chartForward p (γ t)
    exact (A.map_add (v.1 • E 0 t) (v.2 • E 1 t)).trans (congrArg₂ (·+·) (A.map_smul v.1 (E 0 t)) (A.map_smul v.2 (E 1 t)))
  have hg:horizonScreenGramDet (H.g (γ s)) (D s (1,0)) (D s (0,1))≠0:=by
    change horizonScreenGramDet (H.g (γ s)) ((1:ℝ) • E 0 s+(0:ℝ) • E 1 s) ((0:ℝ) • E 0 s+(1:ℝ) • E 1 s)≠0
    rw [one_smul,zero_smul,add_zero,zero_smul,one_smul,zero_add]
    exact hGram
  exact H.other_end_actual_native_two_stage_tube_of_the_real_incoming_frame_owns_its_full_smooth_joint_germ γ D (fun t => L (γ t)) W (1,0) (0,1) s p hs hγ.continuousAt hZ.fst.fst hD hZ.fst.snd hW hPair hg

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_native_double_exponential_over_its_true_marked_orbit_is_smooth_in_generator_time_both_disk_variables_and_height
