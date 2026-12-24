import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_FIRST_EXPONENTIAL_AND_ITS_OWN_TRANSPORTED_NULL_IN_ONE_FIXED_PHYSICAL_CHART_ARE_SMOOTH_FUNCTIONS_OF_THE_OPEN_AMBIENT_MARKED_DATA_AND_READ_BACK_EXACTLY_ON_THE_ORBIT_R3
import TOD6_OTHER_END_ACTUAL_THE_REAL_MARKED_ORBIT_IS_SMOOTH_TO_EVERY_ORDER_IN_ORIGINAL_TIME_IN_ALL_ITS_PHYSICAL_CHARTS_FROM_THE_ACTUAL_AUTONOMOUS_EQUATION_ITSELF_R2
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.other_end_actual_native_two_jet_of_the_open_radial_pair_in_a_given_chart_supplies_both_time_and_radius_jets_of_the_same_original_geodesic_disk
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (γ:ℝ→M) (hγ:Continuous γ) (L:(q:M)→TVec q)
    (E:Fin 2→ℝ→SpaceTimeModel) (lam:(q:M)→TVec q→L[ℝ]ℝ) (s r:ℝ) (a:ℝ×ℝ)
    (hs:γ s∈(extChartAt STModel p).source)
    (hD:∀ t:ℝ,γ t∈(extChartAt STModel p).source →
      let Z:=writtenOriginalMarkedFrame γ L E p
      let G:=originalMarkedFrameField (coordTensor H.g p) (horizonFrameWrittenCovector lam p)
      HasDerivAt Z (G (Z t)) t ∧ ContDiffAt ℝ ∞ G (Z t))
    (hJ:ContDiffAt ℝ (1+1) (H.originalChartFirstRadialPairFromMarkedState p) (r • a,writtenOriginalMarkedFrame γ L E p s)):
    let w:=fun t:ℝ => a.1 • E 0 t+a.2 • E 1 t
    let F:=fun q:ℝ×ℝ => H.actualExpBase (γ q.1,q.2 • w q.1)
    let K:=fun q:ℝ×ℝ => (H.generatorActualTransportEnd ((γ q.1,q.2 • w q.1),L (γ q.1))).2
    ContDiffAt ℝ (1+1) (fun q:ℝ×ℝ => (extChartAt STModel p) (F q)) (s,r) ∧
      ContDiffAt ℝ (1+1) (fun q:ℝ×ℝ => chartForward p (F q) (K q)) (s,r):=by
  let Z:=writtenOriginalMarkedFrame γ L E p
  let e:=extChartAt STModel p
  let w:=fun t:ℝ => a.1 • E 0 t+a.2 • E 1 t
  let F:=fun q:ℝ×ℝ => H.actualExpBase (γ q.1,q.2 • w q.1)
  let K:=fun q:ℝ×ℝ => (H.generatorActualTransportEnd ((γ q.1,q.2 • w q.1),L (γ q.1))).2
  let P:=fun q:ℝ×ℝ => (q.2 • a,Z q.1)
  let Y:=H.originalChartFirstRadialPairFromMarkedState p
  have hZ:ContDiffAt ℝ (1+1) Z s:=(H.other_end_actual_owned_real_generator_and_both_screen_slots_are_jointly_smooth_in_original_time_on_each_true_chart
    γ hγ L E lam p s hs hD).of_le (by simp)
  have hP:ContDiffAt ℝ (1+1) P (s,r):=(contDiffAt_snd.smul contDiffAt_const).prodMk (hZ.comp (f:=Prod.fst) (s,r) contDiffAt_fst)
  have hY:ContDiffAt ℝ (1+1) (Y ∘ P) (s,r):=hJ.comp (f:=P) (s,r) hP
  have hS:∀ᶠ q:ℝ×ℝ in 𝓝 (s,r),γ q.1∈e.source:=(hγ.comp continuous_fst).continuousAt.preimage_mem_nhds
    ((isOpen_extChartAt_source p).mem_nhds hs)
  have hE(t l:ℝ):(l • a).1 • E 0 t+(l • a).2 • E 1 t=l • w t:=by
    change (l*a.1) • E 0 t+(l*a.2) • E 1 t=l • (a.1 • E 0 t+a.2 • E 1 t)
    rw [smul_add,smul_smul,smul_smul]
  have hPair:ContDiffAt ℝ (1+1) (fun q:ℝ×ℝ => (e (F q),chartForward p (F q) (K q))) (s,r):=by
    apply hY.congr_of_eventuallyEq
    filter_upwards [hS] with q hq
    have h:=H.other_end_actual_reconstructing_both_first_radial_slots_from_a_mark_returns_the_same_physical_base_and_parallel_null_for_every_displacement
      p γ L E q.1 hq (q.2 • a)
    change H.originalChartFirstRadialPairFromMarkedState p (q.2 • a,Z q.1)=
      (e (H.actualExpBase (γ q.1,(q.2 • a).1 • E 0 q.1+(q.2 • a).2 • E 1 q.1)),
        chartForward p (H.actualExpBase (γ q.1,(q.2 • a).1 • E 0 q.1+(q.2 • a).2 • E 1 q.1))
          (H.generatorActualTransportEnd ((γ q.1,(q.2 • a).1 • E 0 q.1+(q.2 • a).2 • E 1 q.1),L (γ q.1))).2) at h
    rw [hE] at h
    exact h.symm
  exact ⟨hPair.fst,hPair.snd⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_native_two_jet_of_the_open_radial_pair_in_a_given_chart_supplies_both_time_and_radius_jets_of_the_same_original_geodesic_disk
