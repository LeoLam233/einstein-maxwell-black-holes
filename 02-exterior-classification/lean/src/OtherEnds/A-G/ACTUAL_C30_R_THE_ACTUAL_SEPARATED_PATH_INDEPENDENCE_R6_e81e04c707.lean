import TOD6_OTHER_END_ACTUAL_C30R_THE_ACTUAL_BIFURCATION_ORIGIN_RELATION_ON_THE_SIGNED_PHYSICAL_CUT_PHASES_IS_SINGLE_VALUED_IN_THE_SEPARATED_SPACE_AND_TRANSPORTS_UNDER_EVERY_REAL_KILLING_TIME_AND_ANY_SAME_RAY_REREADING

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
variable [MeasurableSpace M][BorelSpace M]
inductive OriginalSignedGeneratorReadStep (H:ClassificationInput (M:=M) (S:=S)):
    Bool×(M×SpaceTimeModel)→Bool×(M×SpaceTimeModel)→Prop where
  | ordinary (b:Bool)(z w:M×SpaceTimeModel)(same:H.originalSameOrientedAffineGenerator z w):OriginalSignedGeneratorReadStep H (b,z) (b,w)
  | corner (l:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))(double:l.point∈H.HplusClosed∩H.HminusClosed)
      (A B:H.ActualDoubleAxisMark l)(b c:Bool):OriginalSignedGeneratorReadStep H (b,A.phase b) (c,B.phase c)
theorem any_finite_walk_of_true_signed_generator_rereadings_and_actual_same_label_double_axis_switches_transports_the_initial_original_separated_origin_without_ambiguity_in_either_direction
    [T2Space M](H:ClassificationInput (M:=M) (S:=S)):
    ∀{u v:Bool×(M×SpaceTimeModel)},Relation.ReflTransGen H.OriginalSignedGeneratorReadStep u v→
      ∀l:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside),H.OriginalSignedCutRayOrigin u.1 u.2 l↔H.OriginalSignedCutRayOrigin v.1 v.2 l:=by
  have law:=H.the_true_incidence_between_an_oriented_cut_phase_and_a_separated_bifurcation_origin_is_functional_preserved_on_its_whole_actual_ray_and_equivariant_for_every_original_stationary_time
  have ray:=H.original_same_oriented_affine_generator_is_an_equivalence_on_actual_physical_phases
  have step{u v:Bool×(M×SpaceTimeModel)}(st:H.OriginalSignedGeneratorReadStep u v)(l:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)):
        H.OriginalSignedCutRayOrigin u.1 u.2 l↔H.OriginalSignedCutRayOrigin v.1 v.2 l:=by
    cases st with
    | ordinary b z w same=>exact ⟨fun h=>law.2.1 b z w l h same,fun h=>law.2.1 b w z l h (ray.symm same)⟩
    | corner m both A B b c=>
      have s:H.OriginalSignedCutRayOrigin b (A.phase b) m:=⟨both,A,ray.refl _⟩
      have t:H.OriginalSignedCutRayOrigin c (B.phase c) m:=⟨both,B,ray.refl _⟩
      constructor
      · intro first
        have eq:l=m:=law.1 b (A.phase b) l m first s
        exact eq.symm ▸ t
      · intro last
        have eq:l=m:=law.1 c (B.phase c) l m last t
        exact eq.symm ▸ s
  intro u v walk
  induction walk with
  | refl=>intro l;exact Iff.rfl
  | tail _ last ih=>intro l;exact (ih l).trans (step last l)
end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.any_finite_walk_of_true_signed_generator_rereadings_and_actual_same_label_double_axis_switches_transports_the_initial_original_separated_origin_without_ambiguity_in_either_direction
