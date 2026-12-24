import C30RSeatEndsTheActualBareExteriorHasOneCountedEndRosterWhoseOrdinaryBranchesUseTheirGenuineNormalizedClocksAndTheirOwnPhysicalMetricAndFieldOnExactlyTheSameDisjointLogarithmicProducts
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]


/-- The period is computed on this already selected R and its intrinsic
stationary action F. The normalized ordinary reference may change; every
other actual reference is preserved literally in the resulting end atlas. -/
theorem the_same_original_degree_section_and_its_own_positive_stationary_periods_normalize_the_ordinary_references_while_preserving_each_complete_or_partly_missing_physical_end
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 (onto:∀q:OrbitSpace H.flow H.outside,∃z:R.sectionSet,H.actualOrbitProjection z.val=q)
 {P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}{k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)}
 {U:Set (edgeOf R.sectionSet)}{b:U→H.originalPhysicalSeparatedDoubleSurface}
 {B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val}
 (dyn:NativeMixedLabelDynamics R P k U b)
 (D₀:∀c:edgeComponents R.sectionSet,PhysicalReferenceForOneOriginalMark R c)
 (owned:∀c,OriginalConcreteSourceOfItsMarkedComponent R P U b B c (D₀ c))
 (mixed:∀c,¬(∃up:Bool,∀l∈c.val,l.val.point∈(if up then H.Hplus else H.Hminus))→
   (∃a>0,a≤(D₀ c).use ∧ InjOn (D₀ c).g {z|z.1.val<a}) ∧
   ∃v>0,v≤(D₀ c).use ∧ ∀r:↥(Ioo (0:ℝ) (D₀ c).a),r.val<v→actualPositiveMaterialPricesForTheNormalizedSection R (D₀ c) r)
 (periods:∀(c:edgeComponents R.sectionSet)(up:Bool),(∀l∈c.val,l.val.point∈(if up then H.Hplus else H.Hminus))→∃T>0,∀x∈c.val,P T x=x):
 ∃D:∀c:edgeComponents R.sectionSet,PhysicalReferenceForOneOriginalMark R c,
 (∀c,OriginalConcreteSourceOfItsMarkedComponent R P U b B c (D c)) ∧
 (∀c,TrueNormalizedPeriodicPhysicalPriceOfTheActualCountedOrdinaryBranch R P c (D c) ∨
   ((¬∃up:Bool,∀l∈c.val,l.val.point∈(if up then H.Hplus else H.Hminus)) ∧ D c=D₀ c)) ∧
    let Q := OrbitSpace H.flow H.outside
    let I := edgeComponents R.sectionSet
    ∃ (r : ℝ) (_ : R.R<r) (t : I→ℝ),
    ∃ eOuter : OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere),
    ∃ e : ∀ i : I,OpenPartialHomeomorph Q (ℝ×↥i.val),
      eOuter.source=H.actualTailQuotient '' {u:H.FarLabel | r<‖u.val‖} ∧
      eOuter.target=Ioi (Real.log r) ×ˢ (univ : Set ActualEndUnitSphere) ∧
      (∀ u:H.FarLabel,r<‖u.val‖→
        (eOuter (H.actualTailQuotient u)).1=Real.log ‖u.val‖ ∧
        (eOuter (H.actualTailQuotient u)).2.val=‖u.val‖⁻¹ • u.val) ∧
      (∀ i,t i∈Ioo (0:ℝ) (D i).a ∧
        (e i).source=(D i).b '' {z | z.1.val<t i} ∧
        (e i).target=Ioi (-Real.log (t i)) ×ˢ (univ : Set ↥i.val) ∧
        (∀ a, -Real.log (t i)<a→IsClosed {q:Q | q∈(e i).source ∧ a≤(e i q).1}) ∧
        ∀ a, -Real.log (t i)<a → ∀ y:↥i.val,∃ z : ↥(Ioo (0:ℝ) (D i).a),
          z.val=Real.exp (-a) ∧ (e i).symm (a,y)=(D i).b (z,y)) ∧
      Pairwise (fun i j=>Disjoint (e i).source (e j).source) ∧
      (∀ i,Disjoint (e i).source eOuter.source) ∧
      ∃ b>Real.log r,
        (∀ a≥b,IsClosed {q:Q | q∈eOuter.source ∧ a≤(eOuter q).1}) ∧
        ∀ a≥b,∀ c : I→ℝ,(∀ i,-Real.log (t i)<c i) →
          IsCompact (c30rTod5ActualLogStrictDeep eOuter a ∪ ⋃ i,c30rTod5ActualLogStrictDeep (e i) (c i))ᶜ  :=by
 classical
 have supply(c:edgeComponents R.sectionSet):∃D:PhysicalReferenceForOneOriginalMark R c,
    OriginalConcreteSourceOfItsMarkedComponent R P U b B c D ∧
    (TrueNormalizedPeriodicPhysicalPriceOfTheActualCountedOrdinaryBranch R P c D ∨
      ((¬∃up:Bool,∀l∈c.val,l.val.point∈(if up then H.Hplus else H.Hminus)) ∧ D=D₀ c)) ∧
    (∃s>0,s≤D.use ∧ InjOn D.g {z|z.1.val<s}) ∧
    ∃v>0,v≤D.use ∧ ∀r:↥(Ioo (0:ℝ) D.a),r.val<v→actualPositiveMaterialPricesForTheNormalizedSection R D r:=by
   by_cases pure:∃up:Bool,∀l∈c.val,l.val.point∈(if up then H.Hplus else H.Hminus)
   · obtain ⟨up,ord⟩:=pure
     obtain ⟨T,tp,fix⟩:=periods c up ord
     obtain ⟨D,ch,κ,u,V,N,model,native,price,reference,recut,inv⟩:=
       the_actual_constant_gravity_Gaussian_reference_is_itself_a_fully_paid_counting_packet_on_the_same_original_component_and_its_inverse_reads_the_same_zero_time_normalized_exponential R dyn c up ord T tp fix
     exact ⟨D,Or.inl ⟨up,ord,native⟩,Or.inl ⟨up,ord,T,tp,fix,ch,κ,u,V,N,model,native,reference,recut,inv⟩,one_ordinary_original_counting_packet_keeps_the_uniform_injective_source_of_that_same_positive_material_section R c up D native,price⟩
   · exact ⟨D₀ c,owned c,Or.inr ⟨pure,rfl⟩,mixed c pure⟩
 choose D source physical inj prices using supply
 obtain ⟨v,vu,joint,paid,K,comp,unit⟩:=the_three_actually_owned_physical_readers_of_one_original_degree_section_evaluate_the_real_global_unit_fibre_on_a_common_shrink_of_those_exact_references R D source inj prices
 exact ⟨D,source,physical,c30rTod5_original_unit_count_supplies_one_AF_and_all_original_inner_logs_with_late_compact_physical_core R onto D v vu K comp
   (fun q qc qo=>(c30rTod5_original_unit_count_on_native_radius_pays_exact_subsingleton_native_source_branches D v q (unit q qc qo)).2)⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_original_degree_section_and_its_own_positive_stationary_periods_normalize_the_ordinary_references_while_preserving_each_complete_or_partly_missing_physical_end
