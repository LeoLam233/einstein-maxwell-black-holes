import TOD6_OTHER_END_ACTUAL_SPHERE_REVERSE_SAME_MARKING
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

theorem other_end_original_source_closed_tube_is_same_under_time_reversal
    (R : ℝ) :
    Subtype.val '' H.horizonTimeReverse.closedTube R = Subtype.val '' H.closedTube R := by
  ext p
  constructor
  · rintro ⟨_,⟨b,hb,rfl⟩,rfl⟩
    let c : ℝ × H.FarLabel := (-b.1,b.2)
    refine ⟨H.tailRun c,⟨c,hb,rfl⟩,?_⟩
    rw [H.tailRun_val c,H.horizonTimeReverse.tailRun_val b]
    rfl
  · rintro ⟨_,⟨b,hb,rfl⟩,rfl⟩
    let c : ℝ × H.horizonTimeReverse.FarLabel := (-b.1,b.2)
    refine ⟨H.horizonTimeReverse.tailRun c,⟨c,hb,rfl⟩,?_⟩
    rw [H.horizonTimeReverse.tailRun_val c,H.tailRun_val b]
    change H.flow.eval (-(-b.1)) (H.selectedEnd.ι b.2.val) = _
    rw [neg_neg]

theorem other_end_actual_original_DOC_ray_region_is_same_for_both_directions
    (R : ℝ) (p : H.outside) :
    p.val ∈ H.horizonTimeReverse.rayRegion R ↔ p.val ∈ H.rayRegion R := by
  have hp := p.property
  change p.val ∈ chronoPast H.g H.timeDirection H.saturatedEnd ∩
    chronoFuture H.g H.timeDirection H.saturatedEnd at hp
  change p.val ∈ chronoFuture H.horizonTimeReverse.g H.horizonTimeReverse.timeDirection
      H.horizonTimeReverse.saturatedEnd \ Subtype.val '' H.horizonTimeReverse.closedTube R ↔
    p.val ∈ chronoFuture H.g H.timeDirection H.saturatedEnd \ Subtype.val '' H.closedTube R
  rw [H.horizonTimeReverse_chronoFuture,H.other_end_original_source_closed_tube_is_same_under_time_reversal]
  exact ⟨fun h => ⟨hp.2,h.2⟩,fun h => ⟨hp.1,h.2⟩⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_original_source_closed_tube_is_same_under_time_reversal
#print axioms EMClassification.ClassificationInput.other_end_actual_original_DOC_ray_region_is_same_for_both_directions

