import TOD6_OTHER_END_ACTUAL_SCREEN_ARRIVAL_KEEPS_PATCH
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
variable {H : ClassificationInput (M:=M) (S:=S)} {o : H.outside}

theorem other_end_screen_arrival_positive_rescale
    {A : Set (actualPathClassCover o)} {x : actualPathClassCover o} {k k' : SpaceTimeModel}
    (h : otherEndScreenArrival (H:=H) A x k)
    (s : ℝ) (hs : 0 < s) (he : k' = s • k) : otherEndScreenArrival (H:=H) A x k' := by
  subst k'
  obtain ⟨X,Y,W,Z,c,d,hS,hc,hd,h₁,h₂,hp⟩ := h
  refine ⟨X,Y,W,Z,c,d,hS.rescale s,hc,hd,h₁,h₂,?_⟩
  let B : ChartBilinear := H.g (H.coverPoint o x)
  change 0 < B (s • k) W + B (s • k) Z
  rw [map_smul,smul_apply,smul_apply,← smul_add,smul_eq_mul]
  exact mul_pos hs hp

theorem other_end_screen_arrival_through_positive_rescale
    {A P : Set (actualPathClassCover o)} {x : actualPathClassCover o} {k k' : SpaceTimeModel}
    (h : otherEndScreenArrivalThrough (H:=H) A P x k)
    (s : ℝ) (hs : 0 < s) (he : k' = s • k) : otherEndScreenArrivalThrough (H:=H) A P x k' := by
  subst k'
  obtain ⟨X,Y,W,Z,c,d,hS,hc,hd,h₁,h₂,hp⟩ := h
  refine ⟨X,Y,W,Z,c,d,hS.rescale s,hc,hd,h₁,h₂,?_⟩
  let B : ChartBilinear := H.g (H.coverPoint o x)
  change 0 < B (s • k) W + B (s • k) Z
  rw [map_smul,smul_apply,smul_apply,← smul_add,smul_eq_mul]
  exact mul_pos hs hp

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_screen_arrival_positive_rescale
#print axioms EMClassification.ClassificationInput.other_end_screen_arrival_through_positive_rescale