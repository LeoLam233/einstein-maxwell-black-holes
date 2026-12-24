import TOD6_OTHER_END_ACTUAL_THE_ENTIRE_INTRINSIC_FOUR_COLUMN_SPACETIME_METRIC_OF_THE_TRUE_TUBE_IS_PRESERVED_ON_THE_NO_SHIFTED_HEIGHT_OR_SCREEN_BY_A_PHYSICAL_ORIGINAL_TIME_RESTART
import TOD6_OTHER_END_ACTUAL_THE_GERMS_OF_TWO_TRUE_TUBES_THROUGH_AN_IDENTICAL_PHYSICAL_MARKED_STATE_AGREE_FOR_ALL_DISPLACEMENTS_IN_ONE_COMMON_TIME_NEIGHBORHOOD_WITHOUT_A_GLOBAL_CHOICE_OF_FRAME_FLOW_R2
import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_ORDINARY_UNIT_FLOW_ITSELF_PAYS_ONE_FINITE_TUBE_ATLAS_AT_EVERY_REAL_TIME_WITH_THE_SAME_TRUE_OBSERVER_SCREEN_FRAMES_BOUNDED_CLOCK_AND_ACTUAL_FOUR_COLUMN_JACOBIAN_PRICES_R2
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]


def ClassificationInput.originalIntrinsicTwoSlot
    (H:ClassificationInput (M:=M) (S:=S)) (F:OriginalGeneratorTubeParameters→M) (x u v:OriginalGeneratorTubeParameters):ℝ:=
  H.g (F x) (mfderiv 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel F x u) (mfderiv 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel F x v)

theorem ClassificationInput.other_end_actual_all_intrinsic_metric_pairs_of_the_physical_tube_at_every_real_time_equal_the_exact_same_restarted_mark_on_one_width
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} (γ:P→ℝ→M) (hγ:∀ z:P,Continuous (γ z)) (L W:(q:M)→TVec q)
    (E:P→Fin 2→ℝ→SpaceTimeModel) (σ:P→ℝ→P)
    (hR:∀ z:P,∀ s:ℝ,γ z s=γ (σ z s) 0 ∧ ∀ i:Fin 2,E z i s=E (σ z s) i 0)
    (hDyn:∀ z:P,∀ j:M,∀ s:ℝ,γ z s∈(extChartAt STModel j).source →
      let Z:=writtenOriginalMarkedFrame (γ z) L (E z) j
      let G:=originalMarkedFrameField (coordTensor H.g j) (horizonFrameWrittenCovector (fun q:M => -(H.g q (W q))) j)
      HasDerivAt Z (G (Z s)) s ∧ ContDiffAt ℝ ∞ G (Z s))
    (hA:H.OwnsActualAllTimeOriginalTubeAtlas γ L W E) :
    ∃ δ>0,∀ z:P,∀ s:ℝ,∀ w:ℝ×(ℝ×ℝ),‖w‖<δ → ∀ u v:OriginalGeneratorTubeParameters,
      H.originalIntrinsicTwoSlot (H.originalMarkedOrbitTube (γ z) L W (E z)) (w.1,(w.2,s)) u v=
      H.originalIntrinsicTwoSlot (H.originalMarkedOrbitTube (γ (σ z s)) L W (E (σ z s))) (w.1,(w.2,0)) u v := by
  obtain ⟨I,δ,_,_,hδ,_,_,hAtlas⟩:=hA
  refine ⟨δ,hδ,?_⟩
  intro z s w hw u v
  let y:=σ z s
  let j:=γ z s
  let Ψ:=H.originalMarkedOrbitTube (γ z) L W (E z)
  let Φ:=H.originalMarkedOrbitTube (γ y) L W (E y)
  have hTube:∀ᶠ t in 𝓝 (0:ℝ),∀ (h:ℝ) (u:ℝ×ℝ),Ψ (h,(u,s+t))=Φ (h,(u,t)):=by
    simpa only [zero_add] using H.other_end_actual_identical_original_marked_frames_give_one_physical_tube_germ_for_all_heights_and_all_screen_displacements
      j L W (γ z) (γ y) (hγ z) (hγ y) (E z) (E y) s 0 (hR z s).1 (hR z s).2 (mem_extChartAt_source _)
      (fun t ht => hDyn z j t ht) (fun t ht => (hDyn y j t ht).1)
  obtain ⟨i,_,hS,_⟩:=hAtlas w hw y 0
  exact H.other_end_actual_registration_at_the_same_original_mark_preserves_every_intrinsic_pair_of_physical_tube_columns
    (γ i 0) Ψ Φ s w.1 w.2 u v hTube hS.1 hS.2
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_all_intrinsic_metric_pairs_of_the_physical_tube_at_every_real_time_equal_the_exact_same_restarted_mark_on_one_width
