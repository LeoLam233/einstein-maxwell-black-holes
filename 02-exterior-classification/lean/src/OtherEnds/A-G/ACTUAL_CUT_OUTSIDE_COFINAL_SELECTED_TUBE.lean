import DOC_ACTUAL_TAIL_ORBIT_CUT
import RAY_ACTUAL_ATTAIN_AND_CROSS_R2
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

/-- An original cut point outside the original marked selected tail is
outside its whole stationary tube, by uniqueness of that orbit's hit
on the original acausal cut. -/
theorem other_end_actual_cut_point_outside_cofinal_selected_tail_is_in_ray_region
    (p : H.outside) (hp : p ∈ H.cutInExterior) (R : ℝ)
    (r : ℝ) (hr : r < R) (hNo : p.val ∉ endTail H.selectedEnd.ι r) :
    p.val ∈ H.rayRegion R := by
  refine ⟨p.property.2,?_⟩
  rintro ⟨_,⟨b,hb,rfl⟩,hEq⟩
  have he : H.flow.eval b.1 (H.selectedEnd.ι b.2.val) = p.val :=
    (H.tailRun_val b).symm.trans hEq
  let p₀ := H.originalTailStationaryLine (H.selectedEnd.ι b.2.val)
    ⟨b.2.val,b.2.property,rfl⟩ 0
  have hP₀ : p₀.val = H.selectedEnd.ι b.2.val := H.flow.zero _
  have ho : H.actualOrbitProjection p = H.actualOrbitProjection p₀ := by
    apply Eq.symm
    apply Quotient.sound
    exact ⟨b.1,by rw [hP₀]; exact he⟩
  have hh := (H.actualTailOrbitUniqueCut b.2.val b.2.property).2 p hp ho
  exact hNo ⟨b.2.val,hr.trans_le hb,hP₀.symm.trans (congrArg Subtype.val hh).symm⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_cut_point_outside_cofinal_selected_tail_is_in_ray_region


