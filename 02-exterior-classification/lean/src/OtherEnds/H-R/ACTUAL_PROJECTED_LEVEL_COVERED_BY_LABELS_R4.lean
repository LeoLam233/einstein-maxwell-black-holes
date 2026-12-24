import TOD6_OTHER_END_ACTUAL_GLOBAL_LABEL_TARGET_HIT_R2
import NULL_AREA_RESTRICTED_LABEL_JET_R3
open Set Filter Function MeasureTheory
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable {H : ClassificationInput (M:=M) (S:=S)} {x₀ : H.outside}
    {R : ℝ} {hR : H.R < R} {time : ℝ}

def otherEndActualOriginalEndCoordinate
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion) (p : M) : SpaceModel := by
  classical
  exact if hp : ∃ x, E.R₀ < ‖x‖ ∧ E.ι x = p then Classical.choose hp else 0

theorem other_end_original_end_coordinate_reads_same_native_marking
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion) (x : SpaceModel)
    (hx : E.R₀ < ‖x‖) :
    otherEndActualOriginalEndCoordinate E (E.ι x) = x := by
  classical
  have hx' : ∃ y, E.R₀ < ‖y‖ ∧ E.ι y = E.ι x := ⟨x,hx,rfl⟩
  rw [otherEndActualOriginalEndCoordinate,dite_eq_left hx']
  let y : {x : SpaceModel // E.R₀ < ‖x‖} := ⟨Classical.choose hx',(Classical.choose_spec hx').1⟩
  let z : {x : SpaceModel // E.R₀ < ‖x‖} := ⟨x,hx⟩
  have he : E.ι y.val = E.ι z.val := (Classical.choose_spec hx').2
  have heq : y = z := E.embedded.injective he
  exact congrArg Subtype.val heq

theorem other_end_original_projected_arrival_level_covered_by_actual_labels
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (hs : H.GoodSphere R) (P : SpaceModel →L[ℝ] LabelPlane)
    (T : Set M) (hSub : T ⊆ range H.cut.inclusion) (A : Set SpaceModel)
    (hA : ∀ x ∈ A, E.R₀ < ‖x‖ ∧ E.ι x ∈ T ∧
      ∃ t a, H.admittedRay x₀ hR time a t ∧ H.sphereRayEndpoint R time (t,a) = E.ι x) :
    P '' A ⊆
      (fun a => P (otherEndActualOriginalEndCoordinate E
        (otherEndActualTargetHit (H:=H) (x₀:=x₀) (hR:=hR) (time:=time) T a))) ''
        (H.otherEndActualHitSphereLabels x₀ hR time T) := by
  rintro y ⟨x,hx,rfl⟩
  obtain ⟨hr,hT,t,a,ht,he⟩ := hA x hx
  have hT' : H.sphereRayEndpoint R time (t,a) ∈ T := he.symm ▸ hT
  refine ⟨a,⟨t,ht,hT'⟩,?_⟩
  change P (otherEndActualOriginalEndCoordinate E (otherEndActualTargetHit (H:=H)
    (x₀:=x₀) (hR:=hR) (time:=time) T a)) = P x
  rw [other_end_same_label_target_hit_reads_the_admitted_parameter hs T hSub a t ht hT',he,
    other_end_original_end_coordinate_reads_same_native_marking E x hr]

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_original_end_coordinate_reads_same_native_marking
#print axioms EMClassification.ClassificationInput.other_end_original_projected_arrival_level_covered_by_actual_labels

