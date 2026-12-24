import TOD6_OTHER_END_ACTUAL_ALL_NEAR_RETAINED_TRUE_CORNERS_LIE_IN_THE_SAME_ZERO_CURVE_R2
import TOD6_OTHER_END_ACTUAL_ORIGINAL_ANGLE_GERM_IS_AUTOMATIC_IN_THE_MARKED_ENDPOINT_NEIGHBORHOOD
open Set Filter Function Metric
open scoped Topology Manifold Matrix ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 1450000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]


/-- Actual physical closed conditions at an instant of an open unit arc.
There is no orientation chart, ODE solution, future interval or independent
position/gap datum in the definition. -/
def OtherEndOriginalSmallMarkedArcAt (Q : OriginalKIDEndContext (M:=M) (S:=S))
    (x₀ : Q.raw.outside) (s R : ℝ) (c : ℝ → SpaceModel)
    (l : ℝ → OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside)) (t : ℝ) : Prop :=
  ContDiffAt ℝ 2 c t ∧ ContinuousAt l t ∧ ∀ᶠ z in 𝓝 t,
    R < ‖c z‖ ∧ Q.raw.otherEndActualCutBilinear Q.selectedEnd (c z) (deriv c z) (deriv c z)=1 ∧
    ∃ B : OtherEndOriginalCornerSheetRoom Q x₀ s, B.c.x=c z ∧ B.c.l=l z ∧
      Q.raw.otherEndActualCutBilinear Q.selectedEnd B.c.x (B.c.v-B.c.w) (B.c.v-B.c.w)<1

/-- Every such open marked arc, when it passes through a room, locally
lies in both fixed written sheets of this very room. The assertion
follows from the topology of the original label and the independent
rank of the two actual cuts, not a chosen parametrization. -/
theorem OriginalKIDEndContext.other_end_actual_intrinsic_marked_arc_at_a_corner_lies_in_its_two_fixed_sheets
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃ R ≥ Q.selectedEnd.R₀, ∀ x₀ : Q.raw.outside, ∀ s A : ℝ, ∀ (c : ℝ → SpaceModel)
      (l : ℝ → OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside)) (t : ℝ),
      OtherEndOriginalSmallMarkedArcAt Q x₀ s A c l t →
      ∀ B : OtherEndOriginalCornerSheetRoom Q x₀ s,
        B.c.x=c t → B.c.l=l t → R<‖B.c.x‖ →
        Q.raw.otherEndActualCutBilinear Q.selectedEnd B.c.x (B.c.v-B.c.w) (B.c.v-B.c.w)<1 →
        ∀ᶠ z in 𝓝 t, B.f (c z)=0 ∧ B.g (c z)=0 := by
  obtain ⟨R,hR,hFixed⟩ := Q.other_end_actual_every_near_retained_original_corner_is_a_double_zero_of_this_same_sheet_room
  refine ⟨R,hR,?_⟩
  intro x₀ s A c l t hArc B hX hL hFar hSmall
  obtain ⟨hC,hCont,hTrue⟩ := hArc
  have hc : Tendsto c (𝓝 t) (𝓝 B.c.x) := by simpa only [hX] using hC.continuousAt.tendsto
  have hl : Tendsto l (𝓝 t) (𝓝 B.c.l) := by simpa only [hL] using hCont.tendsto
  filter_upwards [hTrue,hc.eventually (hFixed x₀ s B hFar hSmall),
    hl.eventually B.native_same_side_germ_is_automatic_in_a_label_neighborhood] with z hZ hF hg
  obtain ⟨_,_,D,hx,he,hs⟩ := hZ
  have hp : (l z).point=Q.selectedEnd.ι (c z) := he ▸ D.c.marked.trans (congrArg Q.selectedEnd.ι hx)
  have hG : D.c.l.germ=𝓝[B.A] (Q.selectedEnd.ι (c z)) := by rw [he,hg.2,hp]
  exact hF D hx hG hs

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_intrinsic_marked_arc_at_a_corner_lies_in_its_two_fixed_sheets
