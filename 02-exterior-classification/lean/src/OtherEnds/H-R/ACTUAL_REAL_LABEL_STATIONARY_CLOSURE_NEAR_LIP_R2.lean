import TOD6_OTHER_END_ACTUAL_NEARBY_LIP_STATIONARY_SAME_DEFINING_CLOSURE_R3

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S Y : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace Y]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput

/-- Consume the actual separated label itself: a representative D of
its germ inherits two-sided native stationary closure along every
nearby point of the same lip. No auxiliary side or label is assumed. -/
theorem other_end_actual_separated_label_stationary_near_same_lip
    (H : ClassificationInput (M:=M) (S:=S))
    (l : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
    (D : Set M) (hD : l.germ = 𝓝[D] l.point)
    (j : Y → M) (y : Y) (hj : Tendsto j (𝓝 y) (𝓝 l.point))
    (hJ : ∀ᶠ v in 𝓝 y, j v ∈ closure D) :
    ∀ᶠ v in 𝓝 y, ∀ᶠ s in 𝓝 (0:ℝ), H.flow.eval s (j v) ∈ closure D := by
  obtain ⟨A,hA,_,hG⟩ := l.actual
  obtain ⟨C,hSide⟩ := hA
  have hEq : ∀ᶠ x in 𝓝 l.point, (x ∈ D) = (x ∈ A) :=
    nhdsWithin_eq_iff_eventuallyEqSet.mp (hD.symm.trans hG)
  have hEq' : ∀ᶠ x in 𝓝 l.point, x ∈ D ↔ x ∈ A :=
    hEq.mono (fun _ h => Iff.of_eq h)
  rcases hSide with h|h
  · exact H.other_end_actual_stationary_nearby_lip_stays_in_same_defining_side_closure C A C.neg D
      (Or.inl ⟨h,rfl⟩) hEq' j y hj hJ
  · exact H.other_end_actual_stationary_nearby_lip_stays_in_same_defining_side_closure C A C.pos D
      (Or.inr ⟨h,rfl⟩) hEq' j y hj hJ

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_separated_label_stationary_near_same_lip