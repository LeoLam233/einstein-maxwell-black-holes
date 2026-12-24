import C30RSeatEndsTheOneNormalizedExtremeWedgeOfTheOriginalCountedEndRosterHasItsActualEndClockAndOpenRadiusTogetherWithAllSpacetimeJetsOfBothFieldsOnExactlyTheSameCorotatingMaterialEventsR4
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology
open EMClassification ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod3.StationaryRicci Tod3.StationaryPrimitive Tod3.ChartCovariance Tod4 WedgeEdge
open scoped Topology Manifold ContDiff
open EMClassification.Tod3.SpinObstruction.C30RSeatSpin
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
def ActualNormalizedOrdinaryBranchWithGenuineCompleteExtremeModelAndClock
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 (F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(c:edgeComponents R.sectionSet)
 (D:PhysicalReferenceForOneOriginalMark R c)(e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×↥c.val)):Prop:=
 let C:=c.val
 ∃(up:Bool)(_ :∀l∈c.val,l.val.point∈(if up then H.Hplus else H.Hminus))
   (T:ℝ)(_ :0<T)(_ :∀x∈c.val,F T x=x)(ch:ChartedSpace (ℝ×ℝ) C)(κ:ℝ)
   (u:C→ℝ)(V:ℝ×C→M)(N:(w:ℝ×C)→TVec (V w)),
   letI :ChartedSpace (ℝ×ℝ) C:=ch
   let Q:=if up then H else H.horizonTimeReverse
   let J:=fun (r:ℝ)(w:ℝ×C)=>Q.actualExpBase (V w,r • N w)
   0≤κ ∧ ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N κ ∧
   OriginalSameNativeOrdinarySourcePacket R c up D ∧
   (∀x:↥(Ioo (0:ℝ) D.a)×C,∃hx:J x.1.val (0,x.2)∈H.outside,
     D.b x=H.actualOrbitProjection ⟨J x.1.val (0,x.2),hx⟩) ∧
   (∀x:↥(Ioo (0:ℝ) D.a)×C,(D.g x).val=J x.1.val (D.h (x.1.val,x.2),x.2)) ∧
   (∃d>0,∀r∈Ioo (-d) d,∀y:C,let L:=fun z:ℝ×(ℝ×C)=>J z.1 z.2
     let I4:=RModel.prod (RModel.prod 𝓘(ℝ,ℝ×ℝ))
     ∃G:OpenPartialHomeomorph (ℝ×(ℝ×C)) M,
       (r,0,y)∈G.source ∧ EqOn L G G.source ∧
       ∀z∈G.source,ContMDiffAt I4 STModel ∞ L z ∧ ContMDiffAt STModel I4 ∞ G.symm (L z)) ∧
   (κ=0→NativeExtremePhysicalEquationsAndTheirOwnCoRotatingTemporalOrbitChart R c D e up ch J)


theorem an_ordinary_member_of_the_actual_original_counted_roster_keeps_its_same_generator_and_genuine_zero_time_reader_when_paying_its_full_extreme_temporal_and_both_field_models
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(c:edgeComponents R.sectionSet)
 (D:PhysicalReferenceForOneOriginalMark R c)(info:ActualCompleteChargedExtremeEndOnThisCountedMaterialReference R P c D)
 (one:NonnegativeNormalizedPhysicalPriceOfTheActualCountedOrdinaryBranch R P c D)
 (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×↥c.val))(t:ℝ)(tp:0<t)(ta:t<D.a)
 (et:e.target=Ioi (-Real.log t)×ˢ(univ:Set ↥c.val))
 (ec:∀a,-Real.log t<a→IsClosed {q|q∈e.source∧a≤(e q).1})
 (er:∀a,-Real.log t<a→∀y:↥c.val,∃r:↥(Ioo (0:ℝ) D.a),r.val=Real.exp (-a)∧e.symm (a,y)=D.b (r,y)):
 ActualNormalizedOrdinaryBranchWithGenuineCompleteExtremeModelAndClock R P c D e:=by
 classical
 obtain ⟨up,same,T,Tp,fix,ch,κ,u,V,N,kp,model,native,physical,recut,rooms⟩:=one
 refine ⟨up,same,T,Tp,fix,ch,κ,u,V,N,kp,model,native,physical,recut,rooms,?_⟩
 intro eqv
 subst κ
 exact the_genuine_zero_gravity_reference_and_its_actual_registered_initial_cut_have_their_explicit_static_model_both_all_order_fields_and_the_same_full_future_time_and_orbit_coordinates
   R c D up T Tp ch u V N model info e t tp ta et ec er physical rooms
theorem the_bare_original_marked_exterior_has_its_genuine_counted_extreme_end_models_including_the_normalized_future_clock_the_actual_static_metric_and_the_original_Faraday_field_on_the_same_cofinal_coordinate_rooms
 (H:ClassificationInput (M:=M) (S:=S))(core:H.OriginalMarkedCofinalCore)(z₀:H.FarLabel) :
 ∃R:OriginalC30RSignedDegreeSection H,(∀q:OrbitSpace H.flow H.outside,∃z:R.sectionSet,H.actualOrbitProjection z.val=q) ∧
 let E₀:=edgeOf R.sectionSet;let X:=H.originalPhysicalSeparatedDoubleSurface
 ∃(P:ℝ→E₀→E₀)(k:E₀→Bool×(M×SpaceTimeModel))(U:Set E₀)(b:U→X),
 IsOpen U ∧ doubleEdgeOf R⊆U ∧ (∀s y,P s y∈U↔y∈U) ∧ NativeMixedLabelDynamics R P k U b ∧
 (∀x:U,∀m:X,H.OriginalSignedCutRayOrigin (k x.val).1 (k x.val).2 m.val↔m=b x) ∧
 (∀u:U,∀s,∀z:U,z.val=P s u.val→b z=H.originalDoubleKillingLabel s (b u)) ∧
 ∃(B:(m:X)→H.ActualDoubleAxisMark m.val)(D₀:∀c:edgeComponents R.sectionSet,PhysicalReferenceForOneOriginalMark R c),
 (∀i,OriginalConcreteSourceOfItsMarkedComponent R P U b B i (D₀ i)) ∧
 C30RTod5TheSameCountingRosterHasItsFutureMeasuredPartlyMissingSectorsWithTheirActualMiddleAngles R P k U b B D₀ ∧
 (∀ c:edgeComponents R.sectionSet,∃p>0,∀y∈c.val,P p y=y) ∧
 ∃D:∀c:edgeComponents R.sectionSet,PhysicalReferenceForOneOriginalMark R c,
 (∀c,OriginalConcreteSourceOfItsMarkedComponent R P U b B c (D c)) ∧
 (∀c,NonnegativeNormalizedPhysicalPriceOfTheActualCountedOrdinaryBranch R P c (D c) ∨
   ((¬∃up:Bool,∀l∈c.val,l.val.point∈(if up then H.Hplus else H.Hminus)) ∧ D c=D₀ c)) ∧
 (∀c,ActualCompleteChargedExtremeEndOnThisCountedMaterialReference R P c (D c)) ∧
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
      (∀ i,ActualNormalizedOrdinaryBranchWithGenuineCompleteExtremeModelAndClock R P i (D i) (e i) ∨
        ((¬∃up:Bool,∀l∈i.val,l.val.point∈(if up then H.Hplus else H.Hminus)) ∧ D i=D₀ i)) ∧
      Pairwise (fun i j=>Disjoint (e i).source (e j).source) ∧
      (∀ i,Disjoint (e i).source eOuter.source) ∧
      ∃ b>Real.log r,
        (∀ a≥b,IsClosed {q:Q | q∈eOuter.source ∧ a≤(eOuter q).1}) ∧
        ∀ a≥b,∀ c : I→ℝ,(∀ i,-Real.log (t i)<c i) →
          IsCompact (c30rTod5ActualLogStrictDeep eOuter a ∪ ⋃ i,c30rTod5ActualLogStrictDeep (e i) (c i))ᶜ :=by
 classical
 obtain ⟨R,onto,P,k,U,b,uo,du,ui,dyn,read,act,B,D₀,own₀,meas,periods,D,owned,original,rates,r,rr,t,outer,inner,os,ot,outerReader,ins,apart,sep,d,dr,oc,late⟩:=
   the_bare_original_marked_exterior_has_its_one_counted_physical_end_roster_with_the_original_metric_and_Faraday_field_converging_in_every_spacetime_jet_on_all_times_of_each_normalized_extreme_end H core z₀
 refine ⟨R,onto,P,k,U,b,uo,du,ui,dyn,read,act,B,D₀,own₀,meas,periods,D,owned,original,rates,r,rr,t,outer,inner,os,ot,outerReader,ins,?_,apart,sep,d,dr,oc,late⟩
 intro i
 rcases original i with one|mixed
 · obtain ⟨ti,_,target,closed,reader⟩:=ins i
   exact Or.inl (an_ordinary_member_of_the_actual_original_counted_roster_keeps_its_same_generator_and_genuine_zero_time_reader_when_paying_its_full_extreme_temporal_and_both_field_models R P i (D i) (rates i) one (inner i) (t i) ti.1 ti.2 target closed reader)
 · exact Or.inr mixed
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_bare_original_marked_exterior_has_its_genuine_counted_extreme_end_models_including_the_normalized_future_clock_the_actual_static_metric_and_the_original_Faraday_field_on_the_same_cofinal_coordinate_rooms
