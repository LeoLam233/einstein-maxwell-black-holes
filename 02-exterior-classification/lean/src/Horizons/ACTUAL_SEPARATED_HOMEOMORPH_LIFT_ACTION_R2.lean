import TOD6_HORIZON_ACTUAL_SEPARATED_HOMEOMORPH_LIFT_MAP_R2
import TOD6_HORIZON_ACTUAL_SEPARATED_PHYSICAL_PAIR_HAUSDORFF_R2
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {X : Type*} [TopologicalSpace X]

theorem original_actual_homeomorph_inverse_preserves_exterior
    (E : Set X) (f : X ≃ₜ X) (hE : f '' E = E) :
    f.symm '' E = E := by
  calc
    _ = f.symm '' (f '' E) := congrArg (Set.image f.symm) hE.symm
    _ = E := by rw [Set.image_image]; simp

def originalActualExteriorLiftHomeomorph
    (E : Set X) (f : X ≃ₜ X) (hE : f '' E = E) :
    OriginalExteriorSideGerm (originalExteriorSideLabels E) ≃ₜ
      OriginalExteriorSideGerm (originalExteriorSideLabels E) where
  toFun := originalActualExteriorLiftHomeomorphMap E f hE
  invFun := originalActualExteriorLiftHomeomorphMap E f.symm
    (original_actual_homeomorph_inverse_preserves_exterior E f hE)
  left_inv l := by
    apply original_exterior_side_germs_eq_on_point_and_filter
    · exact f.symm_apply_apply l.point
    · change Filter.map f.symm (Filter.map f l.germ) = l.germ
      rw [Filter.map_map]
      have h : f.symm ∘ f = id := funext f.symm_apply_apply
      rw [h,Filter.map_id]
  right_inv l := by
    apply original_exterior_side_germs_eq_on_point_and_filter
    · exact f.apply_symm_apply l.point
    · change Filter.map f (Filter.map f.symm l.germ) = l.germ
      rw [Filter.map_map]
      have h : f ∘ f.symm = id := funext f.apply_symm_apply
      rw [h,Filter.map_id]
  continuous_toFun := original_actual_exterior_lift_homeomorph_map_continuous E f hE
  continuous_invFun := original_actual_exterior_lift_homeomorph_map_continuous E f.symm _

theorem original_actual_exterior_homeomorph_lift_respects_composition
    (E : Set X) (f g : X ≃ₜ X) (hf : f '' E = E) (hg : g '' E = E)
    (hfg : (f.trans g) '' E = E)
    (l : OriginalExteriorSideGerm (originalExteriorSideLabels E)) :
    originalActualExteriorLiftHomeomorph E (f.trans g) hfg l =
      originalActualExteriorLiftHomeomorph E g hg (originalActualExteriorLiftHomeomorph E f hf l) := by
  apply original_exterior_side_germs_eq_on_point_and_filter
  · rfl
  · change Filter.map (g ∘ f) l.germ = Filter.map g (Filter.map f l.germ)
    rw [Filter.map_map]

end
end EMClassification
#print axioms EMClassification.original_actual_homeomorph_inverse_preserves_exterior
#print axioms EMClassification.originalActualExteriorLiftHomeomorph
#print axioms EMClassification.original_actual_exterior_homeomorph_lift_respects_composition