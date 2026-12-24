import TOD6_HORIZON_ACTUAL_SEPARATED_PERSISTENT_BRANCH_CLOSED_WINDOW_R2
import TOD6_HORIZON_ACTUAL_CORNER_ACTUAL_CLOSED_SIDE_QUADRANT_R2
open Set Filter
open scoped Topology
namespace EMClassification
noncomputable section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def originalActualClosedSetChartHomeomorph
    (a : OpenPartialHomeomorph X Y) (C : Set X) (Q : Set Y)
    (hCS : C ⊆ a.source) (hRead : ∀ x ∈ a.source, x ∈ C ↔ a x ∈ Q) :
    (↥C) ≃ₜ (↥(a.target ∩ Q)) where
  toFun x := ⟨a x, a.map_source (hCS x.2),(hRead x (hCS x.2)).mp x.2⟩
  invFun y := ⟨a.symm y, (hRead _ (a.symm.map_source y.2.1)).mpr
    (by rw [a.right_inv y.2.1]; exact y.2.2)⟩
  left_inv x := Subtype.ext (a.left_inv (hCS x.2))
  right_inv y := Subtype.ext (a.right_inv y.2.1)
  continuous_toFun :=
    (a.continuousOn.comp_continuous continuous_subtype_val (fun x => hCS x.2)).subtype_mk _
  continuous_invFun :=
    (a.symm.continuousOn.comp_continuous continuous_subtype_val (fun y => y.2.1)).subtype_mk _

end
end EMClassification
#print axioms EMClassification.originalActualClosedSetChartHomeomorph