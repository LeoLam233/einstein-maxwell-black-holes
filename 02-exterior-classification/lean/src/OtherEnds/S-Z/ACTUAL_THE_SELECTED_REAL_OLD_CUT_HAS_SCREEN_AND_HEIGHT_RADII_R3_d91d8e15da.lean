import TOD6_OTHER_END_ACTUAL_THE_SAME_ACTUAL_MARKED_TUBE_BASED_OVER_THE_SELECTED_OLD_CUT_HAS_NO_POSITIVE_CENTRAL_RETURN_AND_MISSES_THE_WHOLE_UPPER_ANNULUS_ON_A_REAL_UNIFORM_SCREEN_DISK_R3
import TOD6_OTHER_END_ACTUAL_THE_GERMS_OF_TWO_TRUE_TUBES_THROUGH_AN_IDENTICAL_PHYSICAL_MARKED_STATE_AGREE_FOR_ALL_DISPLACEMENTS_IN_ONE_COMMON_TIME_NEIGHBORHOOD_WITHOUT_A_GLOBAL_CHOICE_OF_FRAME_FLOW_R2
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

def ClassificationInput.OwnsSelectedSectionAllTimeAnnulus {P:Type*}
    (H:ClassificationInput (M:=M) (S:=S)) (x₀:H.cutInExterior) (γ:P→ℝ→M) (L W:(p:M)→TVec p) (E:P→Fin 2→ℝ→SpaceTimeModel):Prop:=
  ∃ R>0,(∀ z:P,∀ s:ℝ,∀ r∈Ioc (0:ℝ) R,H.originalMarkedOrbitTube (γ z) L W (E z) (r,(0,s))∉Subtype.val '' H.actualExteriorSectionComponent x₀) ∧
   ∀ rr∈Ioc (0:ℝ) R,∃ δ>0,∀ a:ℝ×ℝ,‖a‖<δ → ∀ z:P,∀ s:ℝ,∀ r∈Icc (rr/2) rr,
       H.originalMarkedOrbitTube (γ z) L W (E z) (r,(a,s))∈H.outside ∧
       H.originalMarkedOrbitTube (γ z) L W (E z) (r,(a,s))∉Subtype.val '' H.actualExteriorSectionComponent x₀

theorem ClassificationInput.other_end_actual_the_selected_cut_central_and_whole_annular_nonreturn_follow_every_true_time_of_a_restarted_marked_family_without_moving_the_annulus_or_the_component
    (H:ClassificationInput (M:=M) (S:=S)) (x₀:H.cutInExterior) {P:Type*} (γ:P→ℝ→M) (hγ:∀ z:P,Continuous (γ z)) (L W:(q:M)→TVec q)
    (E:P→Fin 2→ℝ→SpaceTimeModel) (σ:P→ℝ→P)
    (hR:∀ z:P,∀ s:ℝ,γ z s=γ (σ z s) 0 ∧ ∀ i:Fin 2,E z i s=E (σ z s) i 0)
    (hDyn:∀ z:P,∀ j:M,∀ s:ℝ,γ z s∈(extChartAt STModel j).source →
      let Z:=writtenOriginalMarkedFrame (γ z) L (E z) j
      let G:=originalMarkedFrameField (coordTensor H.g j) (horizonFrameWrittenCovector (fun q:M => -(H.g q (W q))) j)
      HasDerivAt Z (G (Z s)) s ∧ ContDiffAt ℝ ∞ G (Z s))
    (h:H.OwnsSelectedSectionMarkedAnnulus x₀ γ L W E):H.OwnsSelectedSectionAllTimeAnnulus x₀ γ L W E:=by
  obtain ⟨R,hR',hNo,hA⟩:=h
  let Ψ:=fun z:P => H.originalMarkedOrbitTube (γ z) L W (E z)
  have he(z:P)(s:ℝ)(r:ℝ)(a:ℝ×ℝ):Ψ z (r,(a,s))=Ψ (σ z s) (r,(a,0)):=by
    let j:=γ z s
    have hg:=H.other_end_actual_identical_original_marked_frames_give_one_physical_tube_germ_for_all_heights_and_all_screen_displacements
      j L W (γ z) (γ (σ z s)) (hγ z) (hγ _) (E z) (E (σ z s)) s 0 (hR z s).1 (hR z s).2 (mem_extChartAt_source _)
      (hDyn z j) (fun t ht => (hDyn (σ z s) j t ht).1)
    simpa only [add_zero] using hg.self_of_nhds r a
  refine ⟨R,hR',fun z s r hr => (congrArg (fun q:M=>q∉Subtype.val '' H.actualExteriorSectionComponent x₀) (he z s r 0)).mpr (hNo (σ z s) r hr),?_⟩
  intro rr hrr
  obtain ⟨δ,hδ,hA'⟩:=hA rr hrr
  exact ⟨δ,hδ,fun a ha z s r hr=>(congrArg (fun q:M=>q∈H.outside ∧ q∉Subtype.val '' H.actualExteriorSectionComponent x₀) (he z s r a)).mpr
    (hA' a ha (σ z s) r hr)⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_the_selected_cut_central_and_whole_annular_nonreturn_follow_every_true_time_of_a_restarted_marked_family_without_moving_the_annulus_or_the_component
