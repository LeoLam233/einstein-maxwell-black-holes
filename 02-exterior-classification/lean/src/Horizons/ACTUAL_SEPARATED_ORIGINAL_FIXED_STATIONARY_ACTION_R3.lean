import TOD6_HORIZON_ACTUAL_SEPARATED_HOMEOMORPH_LIFT_ACTION_R2
import DOC_ORIGINAL_STATIONARY_CHRONOLOGY
import NULL_AREA_ACTUAL_VOLUME_STATIONARY_PIECE_R4
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.actual_stationary_homeomorph_image_exterior_exact
    (H : ClassificationInput (M:=M) (S:=S)) (t : ℝ) :
    H.actualStationaryHomeomorph t '' H.outside = H.outside := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact H.outside_stationary t hx
  · intro x hx
    refine ⟨H.flow.eval (-t) x,H.outside_stationary (-t) hx,?_⟩
    exact (H.actualStationaryHomeomorph t).apply_symm_apply x

def ClassificationInput.actualSeparatedStationaryHomeomorph
    (H : ClassificationInput (M:=M) (S:=S)) (t : ℝ) :
    OriginalExteriorSideGerm (originalExteriorSideLabels H.outside) ≃ₜ
      OriginalExteriorSideGerm (originalExteriorSideLabels H.outside) :=
  originalActualExteriorLiftHomeomorph H.outside (H.actualStationaryHomeomorph t)
    (H.actual_stationary_homeomorph_image_exterior_exact t)

theorem ClassificationInput.actual_separated_stationary_projects_original_flow
    (H : ClassificationInput (M:=M) (S:=S)) (t : ℝ)
    (l : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)) :
    (H.actualSeparatedStationaryHomeomorph t l).point = H.flow.eval t l.point := rfl

theorem ClassificationInput.actual_separated_stationary_fixed_time_group_law
    (H : ClassificationInput (M:=M) (S:=S)) (s t : ℝ)
    (l : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)) :
    H.actualSeparatedStationaryHomeomorph (t+s) l =
      H.actualSeparatedStationaryHomeomorph t (H.actualSeparatedStationaryHomeomorph s l) := by
  have h : (H.actualStationaryHomeomorph s).trans (H.actualStationaryHomeomorph t) =
      H.actualStationaryHomeomorph (t+s) := by
    ext x
    change H.flow.eval t (H.flow.eval s x) = H.flow.eval (t+s) x
    rw [← H.flow.add]
  unfold ClassificationInput.actualSeparatedStationaryHomeomorph
  simpa only [h] using original_actual_exterior_homeomorph_lift_respects_composition H.outside
    (H.actualStationaryHomeomorph s) (H.actualStationaryHomeomorph t)
    (H.actual_stationary_homeomorph_image_exterior_exact s)
    (H.actual_stationary_homeomorph_image_exterior_exact t)
    (h.symm ▸ H.actual_stationary_homeomorph_image_exterior_exact (t+s)) l

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_stationary_homeomorph_image_exterior_exact
#print axioms EMClassification.ClassificationInput.actualSeparatedStationaryHomeomorph
#print axioms EMClassification.ClassificationInput.actual_separated_stationary_projects_original_flow
#print axioms EMClassification.ClassificationInput.actual_separated_stationary_fixed_time_group_law