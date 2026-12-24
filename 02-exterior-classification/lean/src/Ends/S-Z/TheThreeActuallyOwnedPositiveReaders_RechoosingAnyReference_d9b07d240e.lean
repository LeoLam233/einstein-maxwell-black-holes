import C30RSeatEndsTheActualR20StokesIntegralEvaluatedOnItsPhysicalReadersReturnsTheFullSingleOriginalSourceFibreOutsideOneCompactSetR2
import C30RSeatEndsTheFullSignedRosterOfAllThreeActualEndTypesHasASingleJointlyOneToOneDeepParametrizationOfTheOldSectionAndIdentifiesEveryContributingPointOnItsOwnPositiveReferenceBranchR3
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- The cutoff is selected after the physical prices AND injective ranges are known.
No orbit-space injectivity is assumed: the only injection in the input concerns
the actual parametrization of the old spacetime section on each single component. -/
theorem the_three_actually_owned_physical_readers_of_one_original_degree_section_evaluate_the_real_global_unit_fibre_on_a_common_shrink_of_those_exact_references
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 {P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}{U:Set (edgeOf R.sectionSet)}
 {b:U→H.originalPhysicalSeparatedDoubleSurface}{B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val}
 (D:∀c:edgeComponents R.sectionSet,PhysicalReferenceForOneOriginalMark R c)
 (owned:∀c,OriginalConcreteSourceOfItsMarkedComponent R P U b B c (D c))
 (one:∀c,∃s>0,s≤(D c).use ∧ InjOn (D c).g {z|z.1.val<s})
 (prices:∀c,∃a>0,a≤(D c).use ∧ ∀r:↥(Ioo (0:ℝ) (D c).a),r.val<a→actualPositiveMaterialPricesForTheNormalizedSection R (D c) r):
 ∃v:∀c,↥(Ioo (0:ℝ) (D c).a),(∀c,(v c).val<(D c).use) ∧
  Function.Injective (fun z:((c:edgeComponents R.sectionSet)×{z:↥(Ioo (0:ℝ) (D c).a)×↥c.val|z.1.val<(v c).val})=>(D z.1).g z.2.val) ∧
  (∀c,actualPositiveMaterialPricesForTheNormalizedSection R (D c) (v c)) ∧
  ∃K:Set (OrbitSpace H.flow H.outside),IsCompact K ∧ ∀q:OrbitSpace H.flow H.outside,
    q∉K→q∉H.actualOrbitProjection '' ((Subtype.val:H.outside→M) ⁻¹' endTail H.selectedEnd.ι R.R)→
    ∃!z:((c:edgeComponents R.sectionSet)×(↥(Ioo (0:ℝ) (D c).a)×↥c.val)),z.2.1.val<(v z.1).val ∧ (D z.1).b z.2=q:=by
 classical
 obtain ⟨w,wu,joint⟩:=all_three_original_counting_sources_are_jointly_one_to_one_on_the_actual_acausal_section_at_sufficient_depth R D owned one
 choose a pos use pay using prices
 let I:=edgeComponents R.sectionSet
 let Z:=fun c:I=>↥(Ioo (0:ℝ) (D c).a)×↥c.val
 let v(c:I):↥(Ioo (0:ℝ) (D c).a):=⟨min (w c).val (a c)/2,half_pos (lt_min (w c).property.1 (pos c)),
   ((half_lt_self (lt_min (w c).property.1 (pos c))).trans_le (min_le_left _ _)).trans (w c).property.2⟩
 have old(c:I):(v c).val<(w c).val:=(half_lt_self (lt_min (w c).property.1 (pos c))).trans_le (min_le_left _ _)
 have recent(c:I):(v c).val<a c:=(half_lt_self (lt_min (w c).property.1 (pos c))).trans_le (min_le_right _ _)
 have ok(c:I):(v c).val<(D c).use:=(old c).trans (wu c)
 let L:=(c:I)×{z:Z c|z.1.val<(v c).val}
 let W:=(c:I)×{z:Z c|z.1.val<(w c).val}
 let emb:L→W:=fun z=>⟨z.1,z.2.val,z.2.property.trans (old z.1)⟩
 let forget:W→((c:I)×Z c):=fun z=>⟨z.1,z.2.val⟩
 have j:Function.Injective (fun z:L=>(D z.1).g z.2.val):=by
   rintro ⟨i,z⟩ ⟨i',z'⟩ eq
   have same:emb ⟨i,z⟩=emb ⟨i',z'⟩:=joint eq
   have physical:(⟨i,z.val⟩:(c:I)×Z c)=⟨i',z'.val⟩:=congrArg forget same
   obtain rfl : i=i':=congrArg Sigma.fst physical
   have valEq:z.val=z'.val:=eq_of_heq (Sigma.mk.inj_iff.mp physical).2
   exact congrArg (Sigma.mk i) (Subtype.ext valEq)
 have paid(c:I):actualPositiveMaterialPricesForTheNormalizedSection R (D c) (v c):=pay c (v c) (recent c)
 exact ⟨v,ok,j,paid,the_actual_global_integral_of_the_genuine_degree_one_section_gives_one_point_in_its_exact_original_positive_material_reference_fibre_away_from_a_compact_core_and_its_single_ADM_end R D v ok j paid⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_three_actually_owned_physical_readers_of_one_original_degree_section_evaluate_the_real_global_unit_fibre_on_a_common_shrink_of_those_exact_references
