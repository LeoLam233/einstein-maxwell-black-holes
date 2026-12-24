import RAY_ACTUAL_PAST_TIME_JET
import RAY_ACTUAL_LOCAL_PAST_EXTENSION_R2

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
noncomputable section
variable (H : ClassificationInput (M:=M) (S:=S))

theorem Flight.refl (v : M × SpaceTimeModel) : H.Flight 0 v v := by
  obtain ⟨r,hr,u,_,c,_,hv,hc⟩ := H.exists_shortPastFlight v
  have ht := subFlight_suffix hc (right_mem_Icc.mpr hr.le)
  rwa [sub_self,hv] at ht

end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.Flight.refl
