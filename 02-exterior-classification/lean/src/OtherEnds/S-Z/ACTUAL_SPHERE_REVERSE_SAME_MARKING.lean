import TOD6_OTHER_END_ACTUAL_BACKWARD_TIME_REVERSE_READ_R2
import TOD6_OTHER_END_ACTUAL_FORWARD_LEVEL_ADMITTED_R2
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

theorem other_end_actual_original_sphere_is_same_under_time_reversal
    {R : ℝ} (hR : H.R < R) :
    H.otherEndActualReversePoint '' range (H.actualSphereChart hR) =
      range (H.horizonTimeReverse.actualSphereChart (show H.horizonTimeReverse.R < R from hR)) := by
  let hR' : H.horizonTimeReverse.R < R := hR
  have hPoint (a : ActualEndUnitSphere) :
      H.otherEndActualReversePoint (H.actualSphereChart hR a) =
        H.horizonTimeReverse.actualSphereChart hR' a := by
    apply Subtype.ext
    change (H.actualSphereChart hR a).val = (H.horizonTimeReverse.actualSphereChart hR' a).val
    rw [H.actualSphereChart_val hR a,H.horizonTimeReverse.actualSphereChart_val hR' a]
    rfl
  ext p
  constructor
  · rintro ⟨_,⟨a,rfl⟩,rfl⟩
    exact ⟨a,(hPoint a).symm⟩
  · rintro ⟨a,rfl⟩
    exact ⟨H.actualSphereChart hR a,mem_range_self a,hPoint a⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_original_sphere_is_same_under_time_reversal

