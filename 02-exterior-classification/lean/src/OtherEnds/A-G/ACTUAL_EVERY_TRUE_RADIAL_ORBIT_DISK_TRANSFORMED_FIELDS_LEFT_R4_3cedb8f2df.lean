import TOD6_OTHER_END_ACTUAL_THE_COVARIANT_TIME_RATE_ON_THE_ACTUAL_RADIAL_DISK_ROLLS_BACK_FROM_ITS_AFFINE_GRAPH_NORMALIZATION_TO_THE_SAME_ORIGINAL_COORDINATE_METRIC_AT_EVERY_DISPLACED_POINT_R2
import TOD6_OTHER_END_ACTUAL_THE_RAW_COMPACT_ORDINARY_PHASE_FLOW_PAYS_THE_SAME_UNIFORMLY_BOUNDED_NONAFFINITY_FOR_EVERY_GENUINE_INCOMING_FRAME_AND_ITS_WHOLE_PHYSICAL_RADIAL_DISK
open Set Filter Function Metric MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.other_end_actual_whole_ordinary_screen_disk_realizes_its_central_rate_in_the_original_unrenormalized_spacetime_chart
    (H:ClassificationInput (M:=M) (S:=S)) (γ:ℝ→M) (hγ:Continuous γ) (L:(p:M)→TVec p)
    (E:Fin 2→ℝ→SpaceTimeModel) (lam:(p:M)→TVec p→L[ℝ]ℝ) (κ:ℝ)
    (hRate:H.OwnsRealRadialScreenDiskRate γ L E κ)
    (hDyn:let p:=γ 0;∀ t:ℝ,γ t∈(extChartAt STModel p).source →
      let Z:=writtenOriginalMarkedFrame γ L E p
      let G:=originalMarkedFrameField (coordTensor H.g p) (horizonFrameWrittenCovector lam p)
      HasDerivAt Z (G (Z t)) t ∧ ContDiffAt ℝ ∞ G (Z t)) :
    let p:=γ 0
    let e:=extChartAt STModel p
    ∃ δ>0,∀ a:ℝ×ℝ,‖a‖<δ →
      let w:=fun t:ℝ => a.1 • E 0 t+a.2 • E 1 t
      let F:=fun q:ℝ×ℝ => H.actualExpBase (γ q.1,q.2 • w q.1)
      let K:=fun q:ℝ×ℝ => (H.generatorActualTransportEnd ((γ q.1,q.2 • w q.1),L (γ q.1))).2
      let j:=e ∘ F
      let V:=fun q:ℝ×ℝ => chartForward p (F q) (K q)
      ∀ r∈Icc (0:ℝ) 1,F (0,r)∈e.source ∧ ContDiffAt ℝ (1+1) j (0,r) ∧ ContDiffAt ℝ (1+1) V (0,r) ∧
        normCutPullNabla (coordTensor H.g p) j V (0,r) (1,0)=κ • V (0,r) := by
  let p:=γ 0
  let e:=extChartAt STModel p
  obtain ⟨U,D,d,hd,hD⟩:=hRate
  obtain ⟨η,hη,hJet⟩:=H.other_end_actual_pair_of_closed_radial_two_jets_comes_from_the_true_marked_orbit_and_physical_transport γ hγ L E lam p 0 (mem_extChartAt_source _) hDyn
  refine ⟨min η d,lt_min hη hd,?_⟩
  intro a ha
  let w:=fun t:ℝ => a.1 • E 0 t+a.2 • E 1 t
  let F:=fun q:ℝ×ℝ => H.actualExpBase (γ q.1,q.2 • w q.1)
  let K:=fun q:ℝ×ℝ => (H.generatorActualTransportEnd ((γ q.1,q.2 • w q.1),L (γ q.1))).2
  let V:=fun q:ℝ×ℝ => chartForward p (F q) (K q)
  let left:=fun q:ℝ×ℝ => (q.2 • a).1 • E 0 q.1+(q.2 • a).2 • E 1 q.1
  let right:=fun q:ℝ×ℝ => q.2 • w q.1
  have hL:left=right:=by
    funext q
    change (q.2*a.1) • E 0 q.1+(q.2*a.2) • E 1 q.1=q.2 • (a.1 • E 0 q.1+a.2 • E 1 q.1)
    rw [smul_add,smul_smul,smul_smul]
  dsimp only
  intro r hr
  obtain ⟨hX,hY⟩:=hJet a (ha.trans_le (min_le_left _ _)) r hr
  let X:=fun (l:ℝ×ℝ→SpaceTimeModel) (q:ℝ×ℝ) => e (H.actualExpBase (γ q.1,l q))
  let Y:=fun (l:ℝ×ℝ→SpaceTimeModel) (q:ℝ×ℝ) => chartForward p (H.actualExpBase (γ q.1,l q)) (H.generatorActualTransportEnd ((γ q.1,l q),L (γ q.1))).2
  have hj:ContDiffAt ℝ (1+1) (e ∘ F) (0,r):=(congrArg (fun l => ContDiffAt ℝ (1+1) (X l) (0,r)) hL).mp hX
  have hv:ContDiffAt ℝ (1+1) V (0,r):=(congrArg (fun l => ContDiffAt ℝ (1+1) (Y l) (0,r)) hL).mp hY
  obtain ⟨hS,hR⟩:=hD a (ha.trans_le (min_le_right _ _)) r hr
  exact ⟨hS,hj,hv,H.other_end_actual_normalized_covariant_rate_at_all_displaced_points_rolls_back_to_the_same_original_chart_metric p (e p) D.L (e ∘ F) V (0,r) (1,0) κ (e.map_source hS) (hj.differentiableAt (by norm_num)) (hv.differentiableAt (by norm_num)) hR⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_whole_ordinary_screen_disk_realizes_its_central_rate_in_the_original_unrenormalized_spacetime_chart
