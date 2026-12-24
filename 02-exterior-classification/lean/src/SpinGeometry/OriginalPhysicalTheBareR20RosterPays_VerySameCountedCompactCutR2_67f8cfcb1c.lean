import C30RSeatEndsTheOriginalMarkedExteriorOwnsItsOnePhysicalAFLogarithmAllItsDisjointSingleInnerReferenceProductsAndTheTrueCompactComplementOfEveryLateTruncationR4
import C30RSeatSpin.OriginalPhysicalTheOriginalQuotientAndItsActualLogarithmicChartsPayTheirOwnBoundaryHomology

/-! Apply the original-quotient homology theorem directly to one actual
R20 output, keeping its exact material angle labels and each original
zero-time inverse. No additional geometric or angular choice enters. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Tod4 C30RSeatEnds
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5800000

universe u v
variable {M : Type u} {S : Type v} [TopologicalSpace M] [TopologicalSpace S]
    [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
    [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- The compact carrier and angular homology on these exact, already named
R20 products. Defining the dependent family at fixed R avoids re-elaborating
its boundary types beneath the existential choice of a physical roster. -/
def ActualR20OwnCountedEndBoundaryHomology
    {H : ClassificationInput (M:=M) (S:=S)} (R : OriginalC30RSignedDegreeSection H)
    (outer : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×ActualEndUnitSphere))
    (inner : ∀i:edgeComponents R.sectionSet,
      OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×↥i.val))
    (d : ℝ) (t : edgeComponents R.sectionSet→ℝ) : Prop :=
  let Q := OrbitSpace H.flow H.outside
  let I := edgeComponents R.sectionSet
  let Y (i:I) := ↥i.val
  let h (j:Option I) := j.elim (d+1) (fun i=>-Real.log (t i)+1)
  ∃ (C : ∀i:Option I,ActualTopologicalProductCollar Q (actualCountedNativeAngles Y i))
    (J : Finset (Option I)),
    (∀ i,i∈J) ∧
    originalDistinctAngularEndCut C h J=(c30rTod5ActualLogStrictDeep outer (d+1) ∪
      ⋃ i,c30rTod5ActualLogStrictDeep (inner i) (h (some i)))ᶜ ∧
    ActualCountedFiniteCutHomology C h J

theorem the_actual_original_R20_roster_already_has_its_own_relative_second_and_angular_first_homology_before_either_maximal_section
    (H : ClassificationInput (M:=M) (S:=S))
    (core : H.OriginalMarkedCofinalCore) (z₀ : H.FarLabel) :
    let Q := OrbitSpace H.flow H.outside
    ∃ R : OriginalC30RSignedDegreeSection H,
      let I := edgeComponents R.sectionSet
      let Y (i:I) := ↥i.val
      ∃ (D : ∀i:I,PhysicalReferenceForOneOriginalMark R i)
        (outer : OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))
        (inner : ∀i:I,OpenPartialHomeomorph Q (ℝ×Y i))
        (r d : ℝ) (t : I→ℝ),
      R.R<r ∧ outer.source=H.actualTailQuotient '' {u:H.FarLabel|r<‖u.val‖} ∧
      (∀ i, (inner i).target=Ioi (-Real.log (t i)) ×ˢ (univ : Set (Y i)) ∧
        ∀ s>-Real.log (t i),∀y:Y i,∃ z : ↥(Ioo (0:ℝ) (D i).a),
          z.val=Real.exp (-s) ∧ (inner i).symm (s,y)=(D i).b (z,y)) ∧
      ActualR20OwnCountedEndBoundaryHomology R outer inner d t := by
  classical
  intro Q
  obtain ⟨R,_,_,_,_,_,_,_,_,_,_,_,_,D,_,r,rr,t,outer,inner,os,ot,_,ins,apart,sep,d,dr,oc,coreLate⟩:=
    the_bare_original_cofinal_exterior_and_its_own_chosen_tail_have_all_the_disjoint_physical_inner_log_products_with_the_literal_material_inverses_and_compact_cores_after_every_late_truncation H core z₀
  let I := edgeComponents R.sectionSet
  let lo (i:I) := -Real.log (t i)
  letI : Finite I := (H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).1.to_subtype
  have row : ActualR20OwnCountedEndBoundaryHomology R outer inner d t := by
    unfold ActualR20OwnCountedEndBoundaryHomology
    exact the_same_actual_outer_and_inner_log_charts_pay_the_original_boundary_homology_before_either_maximal_graph
      (I:=I) (Y:=fun i : I=>↥i.val) H outer inner (Real.log r) d lo dr.le ot
      (fun i=>(ins i).2.2.1) (fun b hb=>oc b hb.le) (fun i=>(ins i).2.2.2.1)
      apart sep (coreLate (d+1) (lt_add_one _).le (fun i=>lo i+1) (fun _=>lt_add_one _))
  refine ⟨R,D,outer,inner,r,d,t,rr,os,?_,row⟩
  exact fun i=>⟨(ins i).2.2.1,(ins i).2.2.2.2⟩

#print axioms the_actual_original_R20_roster_already_has_its_own_relative_second_and_angular_first_homology_before_either_maximal_section
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
