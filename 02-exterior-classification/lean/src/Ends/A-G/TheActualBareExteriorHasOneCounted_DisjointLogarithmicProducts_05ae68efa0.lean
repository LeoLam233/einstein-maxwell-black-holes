import C30RSeatEndsTheOriginalMarkedExteriorOwnsItsOnePhysicalAFLogarithmAllItsDisjointSingleInnerReferenceProductsAndTheTrueCompactComplementOfEveryLateTruncationR4
import C30RSeatEndsTheActuallyNormalizedOrdinaryGeneratorAndItsTrueEinsteinMaxwellTaylorRoomOwnOnePositiveCountingPacketWithTheLiteralSamePhysicalZeroTimeWriterAndNativeLogRadius
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- A fixed counting packet, and not a later choice of a separate normal clock. -/
def TrueNormalizedPeriodicPhysicalPriceOfTheActualCountedOrdinaryBranch
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 (F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(c:edgeComponents R.sectionSet)
 (D:PhysicalReferenceForOneOriginalMark R c):Prop:=
 let C:=c.val
 ∃(up:Bool)(_ :∀l∈c.val,l.val.point∈(if up then H.Hplus else H.Hminus))
   (T:ℝ)(_ :0<T)(_ :∀x∈c.val,F T x=x)(ch:ChartedSpace (ℝ×ℝ) C)(κ:ℝ)
   (u:C→ℝ)(V:ℝ×C→M)(N:(w:ℝ×C)→TVec (V w)),
   letI :ChartedSpace (ℝ×ℝ) C:=ch
   let Q:=if up then H else H.horizonTimeReverse
   let J:=fun (r:ℝ)(w:ℝ×C)=>Q.actualExpBase (V w,r • N w)
   ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N κ ∧
   OriginalSameNativeOrdinarySourcePacket R c up D ∧
   (∀x:↥(Ioo (0:ℝ) D.a)×C,∃hx:J x.1.val (0,x.2)∈H.outside,
     D.b x=H.actualOrbitProjection ⟨J x.1.val (0,x.2),hx⟩) ∧
   (∀x:↥(Ioo (0:ℝ) D.a)×C,(D.g x).val=J x.1.val (D.h (x.1.val,x.2),x.2)) ∧
   ∃d>0,∀r∈Ioo (-d) d,∀y:C,let L:=fun z:ℝ×(ℝ×C)=>J z.1 z.2
     let I4:=RModel.prod (RModel.prod 𝓘(ℝ,ℝ×ℝ))
     ∃G:OpenPartialHomeomorph (ℝ×(ℝ×C)) M,
       (r,0,y)∈G.source ∧ EqOn L G G.source ∧
       ∀z∈G.source,ContMDiffAt I4 STModel ∞ L z ∧ ContMDiffAt STModel I4 ∞ G.symm (L z)

theorem the_bare_original_spacetime_has_one_physical_end_atlas_whose_single_zero_time_inverses_use_the_periodically_normalized_charged_Gaussian_writers_on_all_ordinary_components
 (H:ClassificationInput (M:=M) (S:=S))(core:H.OriginalMarkedCofinalCore)(z₀:H.FarLabel):
 ∃R:OriginalC30RSignedDegreeSection H,(∀q:OrbitSpace H.flow H.outside,∃z:R.sectionSet,H.actualOrbitProjection z.val=q) ∧
 let E:=edgeOf R.sectionSet;let X:=H.originalPhysicalSeparatedDoubleSurface
 ∃(P:ℝ→E→E)(k:E→Bool×(M×SpaceTimeModel))(U:Set E)(b:U→X),
 IsOpen U ∧ doubleEdgeOf R⊆U ∧ (∀s y,P s y∈U↔y∈U) ∧ NativeMixedLabelDynamics R P k U b ∧
 (∀x:U,∀m:X,H.OriginalSignedCutRayOrigin (k x.val).1 (k x.val).2 m.val↔m=b x) ∧
 (∀u:U,∀s,∀z:U,z.val=P s u.val→b z=H.originalDoubleKillingLabel s (b u)) ∧
 ∃(B:(m:X)→H.ActualDoubleAxisMark m.val),
 ∀(periods:∀(c:edgeComponents R.sectionSet)(up:Bool),(∀l∈c.val,l.val.point∈(if up then H.Hplus else H.Hminus))→∃T>0,∀x∈c.val,P T x=x),
 ∃D:∀c:edgeComponents R.sectionSet,PhysicalReferenceForOneOriginalMark R c,
 (∀c,OriginalConcreteSourceOfItsMarkedComponent R P U b B c (D c)) ∧
 (∀c,TrueNormalizedPeriodicPhysicalPriceOfTheActualCountedOrdinaryBranch R P c (D c) ∨
   ((¬∃up:Bool,∀l∈c.val,l.val.point∈(if up then H.Hplus else H.Hminus)) ∧
    ((∃all:c.val⊆U,OriginalAttainedMarkedPhysicalCountingSource R c (fun y:↥c.val=>b ⟨y.val,all y.property⟩) B (D c)) ∨
      ((c.val∩U).Nonempty ∧ (c.val\U).Nonempty ∧ OriginalSameNativePartlyMissingSourcePacket R c P (D c))))) ∧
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
 obtain ⟨R,onto,P,k,U,b,uo,du,ui,dyn,read,act,B,ch,man,ordinary,_,parts⟩:=
   the_same_partly_missing_component_of_the_original_signed_degree_section_pays_its_physical_material_prices_and_keeps_its_own_injective_separated_source_packet H core z₀
 refine ⟨R,onto,P,k,U,b,uo,du,ui,dyn,read,act,B,?_⟩
 intro periods
 obtain ⟨x,hx⟩:=NormedSpace.exists_lt_norm ℝ SpaceModel H.R
 have supply(c:edgeComponents R.sectionSet):∃D:PhysicalReferenceForOneOriginalMark R c,
    OriginalConcreteSourceOfItsMarkedComponent R P U b B c D ∧
    (TrueNormalizedPeriodicPhysicalPriceOfTheActualCountedOrdinaryBranch R P c D ∨
   ((¬∃up:Bool,∀l∈c.val,l.val.point∈(if up then H.Hplus else H.Hminus)) ∧
    ((∃all:c.val⊆U,OriginalAttainedMarkedPhysicalCountingSource R c (fun y:↥c.val=>b ⟨y.val,all y.property⟩) B D) ∨
      ((c.val∩U).Nonempty ∧ (c.val\U).Nonempty ∧ OriginalSameNativePartlyMissingSourcePacket R c P D)))) ∧
    (∃s>0,s≤D.use ∧ InjOn D.g {z|z.1.val<s}) ∧
    ∃v>0,v≤D.use ∧ ∀r:↥(Ioo (0:ℝ) D.a),r.val<v→actualPositiveMaterialPricesForTheNormalizedSection R D r:=by
   by_cases pure:∃up:Bool,∀l∈c.val,l.val.point∈(if up then H.Hplus else H.Hminus)
   · obtain ⟨up,ord⟩:=pure
     obtain ⟨T,tp,fix⟩:=periods c up ord
     obtain ⟨D,ch,κ,u,V,N,model,native,price,reference,recut,inv⟩:=
       the_actual_constant_gravity_Gaussian_reference_is_itself_a_fully_paid_counting_packet_on_the_same_original_component_and_its_inverse_reads_the_same_zero_time_normalized_exponential R dyn c up ord T tp fix
     exact ⟨D,Or.inl ⟨up,ord,native⟩,Or.inl ⟨up,ord,T,tp,fix,ch,κ,u,V,N,model,native,reference,recut,inv⟩,one_ordinary_original_counting_packet_keeps_the_uniform_injective_source_of_that_same_positive_material_section R c up D native,price⟩
   · by_cases whole:c.val⊆U
     · obtain ⟨D,source,paid⟩:=every_fully_attained_component_of_the_one_original_R20_origin_atlas_produces_its_own_registered_material_reference_and_full_positive_degree_prices R x hx P k U b dyn read act B c whole
       exact ⟨D,Or.inr (Or.inl ⟨whole,source⟩),Or.inr ⟨pure,Or.inl ⟨whole,source⟩⟩,one_wholly_reached_original_counting_packet_keeps_the_uniform_injective_source_of_that_same_positive_material_section R c _ B D source,paid⟩
     · have miss:(c.val\U).Nonempty:=by
         by_contra h
         exact whole (fun y hy=>by by_contra no;exact h ⟨y,hy,no⟩)
       rcases every_physical_component_is_one_ordinary_sign_or_has_an_actual_double_label R c with ⟨y,yc,yd⟩|p
       · have seen:(c.val∩U).Nonempty:=⟨y,yc,du yd⟩
         obtain ⟨D,native,inj,paid⟩:=parts c ⟨y,yc,yd⟩ miss
         exact ⟨D,Or.inr (Or.inr ⟨seen,miss,native⟩),Or.inr ⟨pure,Or.inr ⟨seen,miss,native⟩⟩,inj,paid⟩
       · exact False.elim (pure p)
 choose D owned physical inj prices using supply
 obtain ⟨v,vu,joint,paid,K,comp,unit⟩:=the_three_actually_owned_physical_readers_of_one_original_degree_section_evaluate_the_real_global_unit_fibre_on_a_common_shrink_of_those_exact_references R D owned inj prices
 refine ⟨D,owned,physical,?_⟩
 exact c30rTod5_original_unit_count_supplies_one_AF_and_all_original_inner_logs_with_late_compact_physical_core R onto D v vu K comp
   (fun q qc qo=>(c30rTod5_original_unit_count_on_native_radius_pays_exact_subsingleton_native_source_branches D v q (unit q qc qo)).2)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_bare_original_spacetime_has_one_physical_end_atlas_whose_single_zero_time_inverses_use_the_periodically_normalized_charged_Gaussian_writers_on_all_ordinary_components
