import TOD6_OTHER_END_ACTUAL_FORWARD_ARRIVAL_CORE_R2
import TOD6_OTHER_END_ACTUAL_BACKWARD_ARRIVAL_CORE
import TOD6_ACTUAL_TIME_REVERSE_HORIZON_AND_RAY_REGION
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput

def otherEndActualReversePoint (H : ClassificationInput (M:=M) (S:=S)) (p : H.outside) :
    H.horizonTimeReverse.outside :=
  ⟨p.val,by rw [H.horizonTimeReverse_outside]; exact p.property⟩

theorem other_end_backward_arrival_is_true_reverse_forward
    (H : ClassificationInput (M:=M) (S:=S)) (B : Set H.outside) (p : H.outside) :
    H.otherEndActualBackwardArrival B p =
      H.horizonTimeReverse.otherEndActualForwardArrival (H.otherEndActualReversePoint '' B)
        (H.otherEndActualReversePoint p) := by
  unfold otherEndActualBackwardArrival otherEndActualForwardArrival
  congr 1
  ext t
  constructor
  · rintro ⟨q,hq,h⟩
    refine ⟨H.otherEndActualReversePoint q,mem_image_of_mem _ hq,?_⟩
    change Chronological H.g (fun x => -H.timeDirection x) p.val (H.flow.eval (-t) q.val)
    simpa only [actualChronological_reverse_iff] using h
  · rintro ⟨_,⟨q,hq,rfl⟩,h⟩
    refine ⟨q,hq,?_⟩
    change Chronological H.g (fun x => -H.timeDirection x) p.val (H.flow.eval (-t) q.val) at h
    simpa only [actualChronological_reverse_iff] using h

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_backward_arrival_is_true_reverse_forward