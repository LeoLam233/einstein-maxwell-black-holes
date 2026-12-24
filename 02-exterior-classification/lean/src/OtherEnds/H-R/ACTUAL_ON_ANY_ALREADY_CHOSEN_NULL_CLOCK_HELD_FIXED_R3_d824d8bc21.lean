import TOD6_OTHER_END_ACTUAL_THE_TRUE_SMOOTH_ORDINARY_NULL_FOLIATION_ROOM_HAS_THE_PHYSICAL_SCREEN_AND_RADICAL_MANIFOLD_COVECTORS_ON_THE_VERY_SAME_CHART_USED_TO_READ_ALL_ORIGINAL_NULL_ARCS_R6
import TOD6_OTHER_END_ACTUAL_IN_ONE_CONNECTED_INTERVAL_OF_ACTUAL_ORDINARY_HORIZON_LABELS_LOCALLY_UNCHANGED_PHYSICAL_SCREEN_READINGS_FORCE_A_FINITE_CHAIN_OF_GENUINE_NONNULL_GENERATOR_SEGMENTS_R2
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.the_already_chosen_actual_ordinary_screen_reader_on_a_true_angular_collar_reads_the_same_smooth_transverse_function_at_all_its_nearby_physical_clocks
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (H:ClassificationInput (M:=M) (S:=S))
    (F:E×ℝ→M) (y:E) (t:ℝ)
    (data:∀ᶠ b in 𝓝 (y,t),ContMDiffAt 𝓘(ℝ,E×ℝ) STModel ∞ F b ∧ F b∈H.HplusClosed ∧
      let c:=fun s:ℝ=>F (b.1,s);MDifferentiableAt RModel STModel c b.2 ∧ H.g (c b.2) (velocity c b.2) (velocity c b.2)=0):
    ∀(ρ:M→OriginalGeneratorTubeParameters)(A:Set M), IsOpen A→F (y,t)∈A→
      (∀ᶠ q in 𝓝 (F (y,t)),ContMDiffAt STModel 𝓘(ℝ,OriginalGeneratorTubeParameters) ∞ ρ q)→
      (∀a b:ℝ,a≤b→∀c:ℝ→M,ContinuousOn c (Icc a b)→MapsTo c (Icc a b) A→MapsTo c (Icc a b) H.HplusClosed→
        (∀s∈Ioo a b,MDifferentiableAt RModel STModel c s ∧ H.g (c s) (velocity c s) (velocity c s)=0)→(ρ (c b)).2.1=(ρ (c a)).2.1)→
      let C:=fun v:E=>(ρ (F (v,t))).2.1
      (∀ᶠ v in 𝓝 y,ContDiffAt ℝ ∞ C v) ∧ ∀ᶠ b in 𝓝 (y,t),(ρ (F b)).2.1=C b.1:=by
  intro ρ A op mem reg arc
  let p:=F (y,t)
  let j:=fun v:E=>(v,t)
  let C:=fun v:E=>(ρ (F (j v))).2.1
  have fj:Continuous j:=continuous_id.prodMk continuous_const
  have ft:Tendsto F (𝓝 (y,t)) (𝓝 p):=data.self_of_nhds.1.continuousAt.tendsto
  have jr:Tendsto j (𝓝 y) (𝓝 (y,t)):=fj.tendsto y
  have inO:=ft.eventually (op.mem_nhds mem)
  obtain ⟨r,rp,raw⟩:=Metric.nhds_basis_ball.mem_iff.mp (data.and inO)
  constructor
  · filter_upwards [jr.eventually data,(ft.comp jr).eventually reg] with v d sr
    have sm:ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E×ℝ) ∞ j v:=contMDiffAt_iff_contDiffAt.mpr (contDiffAt_id.prodMk contDiffAt_const)
    have g:ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,OriginalGeneratorTubeParameters) ∞ (ρ ∘ F ∘ j) v:=sr.comp v (d.1.comp v sm)
    exact (contMDiffAt_iff_contDiffAt.mp g).snd.fst
  · filter_upwards [ball_mem_nhds (y,t) rp] with b near
    have dd:max (dist b.1 y) (dist b.2 t)<r:=near
    obtain ⟨xy,ut⟩:=max_lt_iff.mp dd
    have all(s:ℝ)(hs:s∈uIcc t b.2):(b.1,s)∈ball (y,t) r:=by
      change max (dist b.1 y) (dist s t)<r
      apply max_lt_iff.mpr;refine ⟨xy,?_⟩
      have bound:dist s t≤dist b.2 t:=by
        rw [Real.dist_eq,Real.dist_eq]
        rcases le_total t b.2 with low|high
        · rw [uIcc_of_le low] at hs
          rw [abs_of_nonneg (sub_nonneg.mpr hs.1),abs_of_nonneg (sub_nonneg.mpr low)];linarith [hs.2]
        · rw [uIcc_of_ge high] at hs
          rw [abs_of_nonpos (sub_nonpos.mpr hs.2),abs_of_nonpos (sub_nonpos.mpr high)];linarith [hs.1]
      exact bound.trans_lt ut
    let c:=fun s:ℝ=>F (b.1,s)
    have funA(s:ℝ)(hs:s∈uIcc t b.2):ContinuousAt c s:=(raw (all s hs)).1.1.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
    have one(v w:ℝ)(ord:v≤w)(inc:Icc v w⊆uIcc t b.2):(ρ (c w)).2.1=(ρ (c v)).2.1:=by
      apply arc v w ord c (fun s hs=>(funA s (inc hs)).continuousWithinAt) (fun s hs=>(raw (all s (inc hs))).2) (fun s hs=>(raw (all s (inc hs))).1.2.1)
      intro s hs
      exact (raw (all s (inc (Ioo_subset_Icc_self hs)))).1.2.2
    rcases le_total t b.2 with le|ge
    · exact one t b.2 le (by simpa only [uIcc_of_le le] using (Subset.rfl : Icc t b.2⊆Icc t b.2))
    · exact (one b.2 t ge (by simpa only [uIcc_of_ge ge] using (Subset.rfl : Icc b.2 t⊆Icc b.2 t))).symm
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_already_chosen_actual_ordinary_screen_reader_on_a_true_angular_collar_reads_the_same_smooth_transverse_function_at_all_its_nearby_physical_clocks
