import TOD6_OTHER_END_ACTUAL_THE_ZERO_HEIGHT_SECOND_STAGE_HAS_A_GENUINE_CONTINUOUS_TRANSVERSE_TANGENT_PHASE_ON_AN_OPEN_AMBIENT_NEIGHBORHOOD_OF_EVERY_TRUE_INCOMING_ORTHONORMAL_MARK_AND_RECONSTRUCTS_THE_SAME_PHYSICAL_NULL_R3
import TOD6_OTHER_END_ACTUAL_A_CONTINUOUS_ROUGH_FAMILY_OF_GENUINE_MARKED_CLOCKS_AND_TWO_PHYSICAL_SCREENS_HAS_CONTINUOUS_TANGENT_PHASES_AND_CONTINUOUS_WRITTEN_STATES_IN_EVERY_OVERLAPPING_ORIGINAL_CHART
import TOD6_OTHER_END_ACTUAL_THE_PHYSICAL_TEST_OBSERVER_OF_THE_TRUE_COMPACT_FRAME_FAMILY_REMAINS_NONORTHOGONAL_TO_THE_REAL_PARALLEL_RADIAL_NULL_ON_A_SHARED_DISK_WITHOUT_GLOBAL_TIMELIKENESS_R2
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.other_end_actual_true_displaced_disk_base_and_same_canonical_second_stage_null_have_joint_physical_phase_continuity_on_a_uniform_disk
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} [TopologicalSpace P] [CompactSpace P]
    (γ:P→ℝ→M) (hb:Continuous (fun z:P => γ z 0)) (L W:(p:M)→TVec p) (E:P→Fin 2→ℝ→SpaceTimeModel)
    (hW:∀ p:M,∀ t∈(extChartAt STModel p).target,ContDiffAt ℝ ∞ (writtenTime W p) t)
    (hPair:∀ x:P,let b:=γ x 0;H.g b (L b) (W b)≠0)
    (hSc:∀ x:P,let b:=γ x 0;LightScreen (H.g b) (L b) (E x 0 0) (E x 1 0))
    (hSt:∀ x:P,ContinuousAt (fun y:P => writtenOriginalMarkedFrame (γ y) L (E y) (γ x 0) 0) x) :
    let Φ:=fun q:(ℝ×ℝ)×P => (⟨(H.originalMarkedOrbitDisk (γ q.2) (E q.2) q.1 0,
      H.originalMarkedOrbitTransverse (γ q.2) L W (E q.2) (q.1,0))⟩:OriginalHorizonPhase M)
    ∃ δ>0,∀ a:ℝ×ℝ,‖a‖<δ → ∀ y:P,ContinuousAt Φ (a,y):=by
  let b:=fun y:P => γ y 0
  let Φ:=fun q:(ℝ×ℝ)×P => (⟨(H.originalMarkedOrbitDisk (γ q.2) (E q.2) q.1 0,
      H.originalMarkedOrbitTransverse (γ q.2) L W (E q.2) (q.1,0))⟩:OriginalHorizonPhase M)
  let Ω:= {q:(ℝ×ℝ)×P | ContinuousAt Φ q}
  have hAxis(x:P):((0:ℝ×ℝ),x)∈interior Ω:=by
    let p:=b x
    let e:=extChartAt STModel p
    let Z:=fun y:P => writtenOriginalMarkedFrame (γ y) L (E y) p 0
    let T:=H.originalChartTransversePhaseFromMarkedState p W
    let A:=fun q:(ℝ×ℝ)×P => (q.1,Z q.2)
    let q:((ℝ×ℝ)×P):=(0,x)
    have hs:b x∈e.source:=mem_extChartAt_source _
    have hX:(Z x).1.1∈e.target:=e.map_source hs
    have hB:e.symm (Z x).1.1=b x:=e.left_inv hs
    have hP:let t:=e.symm (Z x).1.1;H.g t (chartBackward p t (Z x).1.2) (W t)≠0:=by
      dsimp only
      rw [hB]
      have hk:chartBackward p (b x) (Z x).1.2=L (b x):=chartBackward_forward p (b x) hs _
      rw [hk];exact hPair x
    have hG:let t:=e.symm (Z x).1.1;horizonScreenGramDet (H.g t) (chartBackward p t (Z x).2.1) (chartBackward p t (Z x).2.2)≠0:=by
      dsimp only
      rw [hB]
      have h₁:chartBackward p (b x) (Z x).2.1=E x 0 0:=chartBackward_forward p (b x) hs _
      have h₂:chartBackward p (b x) (Z x).2.2=E x 1 0:=chartBackward_forward p (b x) hs _
      rw [h₁,h₂]
      exact (congrArg₂ (·-·) (congrArg₂ (·*·) (hSc x).XX (hSc x).YY) (congrArg (fun r:ℝ => r^2) (hSc x).XY)).trans_ne (by norm_num)
    have hT:=H.other_end_actual_the_native_transverse_phase_is_continuous_at_every_input_of_one_open_marked_room_about_the_true_rest_frame
      p (Z x) W hX (hW p) hP hG
    have ha(t:(ℝ×ℝ)×P)(ht:b t.2∈e.source):ContinuousAt A t:=continuous_fst.continuousAt.prodMk
      (ContinuousAt.comp (g:=Z) (f:=Prod.snd)
        (H.other_end_actual_every_initial_marked_state_is_continuously_read_in_every_overlapping_original_chart_not_only_at_its_own_center
          γ L E hb hSt t.2 p ht) (continuous_snd.continuousAt (x:=t)))
    have hs'(t:(ℝ×ℝ)×P)(ht:b t.2∈e.source):∀ᶠ w in 𝓝 t,b w.2∈e.source:=
      (hb.comp continuous_snd).continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds ht)
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [(ha q hs).tendsto.eventually hT,hs' q hs] with t hT' hS
    change ContinuousAt Φ t
    apply (hT'.comp (f:=A) (ha t hS)).congr_of_eventuallyEq
    filter_upwards [hs' t hS] with w hw
    exact (H.other_end_actual_the_transverse_phase_reconstructed_from_a_true_frame_is_its_actual_first_disk_event_and_own_canonical_null
      p (γ w.2) L W (E w.2) 0 hw w.1).symm
  obtain ⟨δ,hδ,hh⟩:=horizon_generator_compact_frame_common_open_radius (interior Ω) isOpen_interior hAxis
  exact ⟨δ,hδ,fun a ha y => (show (a,y)∈Ω from interior_subset (hh a ha y))⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_true_displaced_disk_base_and_same_canonical_second_stage_null_have_joint_physical_phase_continuity_on_a_uniform_disk
