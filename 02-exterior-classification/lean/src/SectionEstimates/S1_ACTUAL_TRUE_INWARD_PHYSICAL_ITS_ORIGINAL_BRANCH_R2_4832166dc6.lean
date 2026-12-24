import TOD4_TOD5_S1_ACTUAL_ONE_TRUE_INWARD_CONSTRAINT_ROOM_PERSISTS_AT_NEARBY_ORIGINAL_LABELS_R2
import TOD6_HORIZON_ACTUAL_SEPARATED_CANONICAL_INTERIOR_HOMEOMORPH

open Set Filter Function Topology
open scoped Topology
namespace EMClassification
noncomputable section
variable {M Z : Type*} [TopologicalSpace M] [TopologicalSpace Z]

/-- Recover one true lift of an actual physical inward motion on
its full joint launch/time domain. At positive times in the chosen
physical open side this is the canonical actual interior label;
at time zero it is the existing label on that same side, even at a
double physical point. No arbitrary ambient path lift is asserted. -/
theorem original_actual_inward_motion_has_joint_lift_on_its_chosen_persistent_branch
    (E U V W : Set M) (Vo : IsOpen V) (VE : V⊆E)
    (branches : ∀ p∈U,∃ B : OriginalLocalExteriorBranchPair E p,B.pos=V∧B.neg=W)
    (D : Set Z) (F : Z→M) (Fc : ContinuousOn F D)
    (keep : MapsTo F D (closure V∩U)) :
    ∃ f : D→OriginalExteriorSideGerm (originalExteriorSideLabels E),Continuous f ∧
      (∀ x : D,(f x).point=F x.val ∧ (f x).germ=𝓝[V] (F x.val)) ∧
      (∀ x : D,F x.val∈V→(f x).point∈E ∧ (f x).germ=𝓝 (F x.val)) ∧
      ∀ (x : D) (l : OriginalExteriorSideGerm (originalExteriorSideLabels E)),
        l∈OriginalExteriorSideGerm.sideWindow (sheets:=originalExteriorSideLabels E) U V→
        l.point=F x.val→f x=l := by
  have K (p : M) (P : p∈closure V∩U) : V∈originalExteriorSideLabels E p := by
    obtain ⟨B,R,_⟩ := branches p P.2
    exact ⟨B,Or.inl R.symm⟩
  let F' : D→(closure V∩U : Set M) := fun z=>⟨F z.val,keep z.property⟩
  have F'c : Continuous F' := (continuousOn_iff_continuous_domRestrict.mp Fc).subtype_mk _
  let f := OriginalExteriorSideGerm.sideSection V U K ∘ F'
  refine ⟨f,(OriginalExteriorSideGerm.section_continuous V U K).comp F'c,fun x=>⟨rfl,rfl⟩,?_,?_⟩
  · intro x V'
    exact ⟨VE V',nhdsWithin_eq_nhds.mpr (Vo.mem_nhds V')⟩
  · intro x l L E'
    apply original_exterior_side_germs_eq_on_point_and_filter
    · exact E'.symm
    · change 𝓝[V] (F x.val)=l.germ
      rw [original_actual_persistent_one_side_window_preserves_its_exact_filter E U V W branches l L,E']

end
end EMClassification
#print axioms EMClassification.original_actual_inward_motion_has_joint_lift_on_its_chosen_persistent_branch
