import TOD4_TOD5_S1_ACTUAL_LABELLED_CLOSURE_RECOVERS_FREQUENT_SAME_ORIGINAL_GERM_CONTACT_R2
import TOD4_TOD5_S1_ACTUAL_ONE_OLD_SIDE_ACCUMULATION_PAYS_INTRINSIC_ORIGINAL_RIM_CONTACT_R3

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- At an ordinary point of the actual labelled weak support,
the only possible contact is the correct old side or the true
old cut. The other ordinary face and collapsed labels cannot
contribute that support point. -/
theorem ClassificationInput.actualS1_canonical_labelled_support_pays_both_intrinsic_ordinary_rim_contacts
    (H : ClassificationInput (M:=M) (S:=S)) (a : H.outside) (S0 : ActualS1RetainedOriginalSides H a)
    (l : ActualS1OriginalLabel H) (L : l∈actualS1OriginalLabelledWeakSupport H a S0) :
    (l.point∉H.HminusClosed→ActualS1LabelIntrinsicRimContact H a S0.past l) ∧
    (l.point∉H.HplusClosed→ActualS1LabelIntrinsicRimContact H a S0.future l) := by
  constructor
  · intro no
    rcases L with ((cut|plus)|minus)|both
    · exact Or.inl (H.actualS1_ambient_projection_of_actual_labelled_closure_reads_same_original_ambient_closure _ l cut)
    · exact (H.actualS1_frequent_one_old_side_pays_the_same_intrinsic_rim_contact a S0 l).1
        (H.actualS1_labelled_closure_forces_frequent_same_original_germ_contact S0.past l plus.2)
    · exact (no minus.1).elim
    · exact (no both.2).elim
  · intro no
    rcases L with ((cut|plus)|minus)|both
    · exact Or.inl (H.actualS1_ambient_projection_of_actual_labelled_closure_reads_same_original_ambient_closure _ l cut)
    · exact (no plus.1).elim
    · exact (H.actualS1_frequent_one_old_side_pays_the_same_intrinsic_rim_contact a S0 l).2
        (H.actualS1_labelled_closure_forces_frequent_same_original_germ_contact S0.future l minus.2)
    · exact (no both.1).elim

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_canonical_labelled_support_pays_both_intrinsic_ordinary_rim_contacts
