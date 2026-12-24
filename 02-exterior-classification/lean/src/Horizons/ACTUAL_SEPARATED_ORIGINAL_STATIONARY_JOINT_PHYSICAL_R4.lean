import TOD6_HORIZON_ACTUAL_SEPARATED_STATIONARY_JOINT_GLOBAL_R3
import TOD6_HORIZON_ACTUAL_SEPARATED_ORIGINAL_FIXED_STATIONARY_ACTION_R3
import DOC_ACTUAL_FLOWBOX_SMOOTH_FORWARD
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.original_actual_separated_stationary_joint_from_same_ambient_windows
    (H : ClassificationInput (M:=M) (S:=S))
    (hAtlas : ∀ l : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside),
      ∃ U V W : Set M, IsOpen U ∧ IsOpen V ∧ IsOpen W ∧ Disjoint V W ∧ V ⊆ H.outside ∧
        H.outside∩U ⊆ V∪W ∧ l.point ∈ U ∧ V ∈ l.germ ∧
        ∀ p ∈ U, ∃ B : OriginalLocalExteriorBranchPair H.outside p, B.pos = V ∧ B.neg = W) :
    Continuous (fun z : ℝ × OriginalExteriorSideGerm (originalExteriorSideLabels H.outside) =>
      H.actualSeparatedStationaryHomeomorph z.1 z.2) := by
  apply original_actual_stationary_joint_continuity_from_zero_time
  · intro l
    obtain ⟨U,V,W,hU,hV,hW,hD,hE,hCov,hlU,hlV,hB⟩ := hAtlas l
    exact original_actual_labeled_stationary_action_continuous_at_zero H.outside
      H.actualStationaryHomeomorph H.actual_stationary_homeomorph_image_exterior_exact
      H.flow_smooth.continuous H.flow.zero l U V W hU hV hW hD hE hCov hlU hlV hB
  · intro t
    exact (H.actualSeparatedStationaryHomeomorph t).continuous
  · intro t s l
    exact H.actual_separated_stationary_fixed_time_group_law s t l

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_actual_separated_stationary_joint_from_same_ambient_windows