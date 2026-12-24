import TOD6_OTHER_END_ACTUAL_THE_GERMS_OF_TWO_TRUE_TUBES_THROUGH_AN_IDENTICAL_PHYSICAL_MARKED_STATE_AGREE_FOR_ALL_DISPLACEMENTS_IN_ONE_COMMON_TIME_NEIGHBORHOOD_WITHOUT_A_GLOBAL_CHOICE_OF_FRAME_FLOW_R2
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.original_marked_orbit_tube_at_zero_height_is_always_its_actual_first_exponential_disk
    (H:ClassificationInput (M:=M) (S:=S)) (γ:ℝ→M) (L W:(q:M)→TVec q)
    (E:Fin 2→ℝ→SpaceTimeModel) (a:ℝ×ℝ) (s:ℝ) :
    H.originalMarkedOrbitTube γ L W E (0,(a,s))=H.originalMarkedOrbitDisk γ E a s:=by
  let q:=H.originalMarkedOrbitDisk γ E a s
  change H.actualExpBase (q,(0:ℝ) • H.originalMarkedOrbitTransverse γ L W E (a,s))=q
  rw [zero_smul]
  have h:=congrArg (fun z:M×SpaceTimeModel => z.1) (H.actualExpPhase_zero_launch q)
  exact h

theorem ClassificationInput.other_end_actual_two_matching_original_marked_states_give_identical_first_disk_curve_germs_and_the_same_radial_transport_at_the_return
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (L W:(a:M)→TVec a)
    (γ₁ γ₂:ℝ→M) (h₁:Continuous γ₁) (h₂:Continuous γ₂)
    (E₁ E₂:Fin 2→ℝ→SpaceTimeModel) (s t:ℝ) (hb:γ₁ s=γ₂ t)
    (he:∀ i:Fin 2,E₁ i s=E₂ i t) (hs:γ₁ s∈(extChartAt STModel p).source)
    (hDyn₁:∀ u:ℝ,γ₁ u∈(extChartAt STModel p).source →
      let Z:=writtenOriginalMarkedFrame γ₁ L E₁ p
      let G:=originalMarkedFrameField (coordTensor H.g p) (horizonFrameWrittenCovector (fun q:M => -(H.g q (W q))) p)
      HasDerivAt Z (G (Z u)) u ∧ ContDiffAt ℝ ∞ G (Z u))
    (hDyn₂:∀ u:ℝ,γ₂ u∈(extChartAt STModel p).source →
      let Z:=writtenOriginalMarkedFrame γ₂ L E₂ p
      let G:=originalMarkedFrameField (coordTensor H.g p) (horizonFrameWrittenCovector (fun q:M => -(H.g q (W q))) p)
      HasDerivAt Z (G (Z u)) u) :
    (∀ᶠ u in 𝓝 (0:ℝ),∀ a:ℝ×ℝ,H.originalMarkedOrbitDisk γ₁ E₁ a (s+u)=H.originalMarkedOrbitDisk γ₂ E₂ a (t+u)) ∧
      ∀ a:ℝ×ℝ,H.originalMarkedOrbitDisk γ₁ E₁ a s=H.originalMarkedOrbitDisk γ₂ E₂ a t ∧
        H.originalMarkedOrbitRadial γ₁ L E₁ (a,s)=H.originalMarkedOrbitRadial γ₂ L E₂ (a,t) := by
  have hT:=H.other_end_actual_identical_original_marked_frames_give_one_physical_tube_germ_for_all_heights_and_all_screen_displacements p L W γ₁ γ₂ h₁ h₂ E₁ E₂ s t hb he hs hDyn₁ hDyn₂
  constructor
  · filter_upwards [hT] with u hu
    intro a
    exact (H.original_marked_orbit_tube_at_zero_height_is_always_its_actual_first_exponential_disk γ₁ L W E₁ a (s+u)).symm.trans
      ((hu 0 a).trans (H.original_marked_orbit_tube_at_zero_height_is_always_its_actual_first_exponential_disk γ₂ L W E₂ a (t+u)))
  · intro a
    unfold ClassificationInput.originalMarkedOrbitDisk ClassificationInput.originalMarkedOrbitRadial
    dsimp only
    rw [hb,he 0,he 1]
    exact ⟨rfl,rfl⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_marked_orbit_tube_at_zero_height_is_always_its_actual_first_exponential_disk
#print axioms EMClassification.ClassificationInput.other_end_actual_two_matching_original_marked_states_give_identical_first_disk_curve_germs_and_the_same_radial_transport_at_the_return
