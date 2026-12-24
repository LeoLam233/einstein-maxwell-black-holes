import C30RSeatEndsTheOneAlreadyCountedOriginalSectionMayNormalizeEveryOrdinaryGeneratorOnItsOwnGenuineStationaryPeriodWithoutReplacingASingleMixedReferenceOrChangingTheUnderlyingDegreeSection
import C30RSeatEndsEveryActuallyNormalizedCountedOrdinaryEndOfTheSameOriginalExteriorHasNonnegativeSurfaceGravityByItsOwnWholeDeepSpacetimeRadiusAndTheOriginalTwoWayStationaryFarLineR2
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]




def NonnegativeNormalizedPhysicalPriceOfTheActualCountedOrdinaryBranch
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
   0≤κ ∧ ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N κ ∧
   OriginalSameNativeOrdinarySourcePacket R c up D ∧
   (∀x:↥(Ioo (0:ℝ) D.a)×C,∃hx:J x.1.val (0,x.2)∈H.outside,
     D.b x=H.actualOrbitProjection ⟨J x.1.val (0,x.2),hx⟩) ∧
   (∀x:↥(Ioo (0:ℝ) D.a)×C,(D.g x).val=J x.1.val (D.h (x.1.val,x.2),x.2)) ∧
   ∃d>0,∀r∈Ioo (-d) d,∀y:C,let L:=fun z:ℝ×(ℝ×C)=>J z.1 z.2
     let I4:=RModel.prod (RModel.prod 𝓘(ℝ,ℝ×ℝ))
     ∃G:OpenPartialHomeomorph (ℝ×(ℝ×C)) M,
       (r,0,y)∈G.source ∧ EqOn L G G.source ∧
       ∀z∈G.source,ContMDiffAt I4 STModel ∞ L z ∧ ContMDiffAt STModel I4 ∞ G.symm (L z)


/-- The distant excluded line in the causal argument comes from the actual
outer chart in this same finite roster. Thus no per-end escape, causal
choice, or unproved sign is an assumption of the normalization. -/
theorem the_physical_counted_log_end_and_the_genuine_outer_AF_chart_of_the_same_exterior_force_every_normalized_ordinary_surface_gravity_to_be_nonnegative
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}
 (c:edgeComponents R.sectionSet)(D:PhysicalReferenceForOneOriginalMark R c)
 (paid:TrueNormalizedPeriodicPhysicalPriceOfTheActualCountedOrdinaryBranch R F c D)
 (r t:ℝ)(eOuter:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×ActualEndUnitSphere))
 (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×↥c.val))
 (origin:eOuter.source=H.actualTailQuotient '' {u:H.FarLabel | r<‖u.val‖})
 (dis:Disjoint e.source eOuter.source)
 (tt:t∈Ioo (0:ℝ) D.a)
 (target:e.target=Ioi (-Real.log t)×ˢ(univ:Set ↥c.val))
 (closed:∀a,-Real.log t<a→IsClosed {q|q∈e.source ∧ a≤(e q).1})
 (read:∀a,-Real.log t<a→∀y:↥c.val,∃v:↥(Ioo (0:ℝ) D.a),
    v.val=Real.exp (-a) ∧ e.symm (a,y)=D.b (v,y)):
 NonnegativeNormalizedPhysicalPriceOfTheActualCountedOrdinaryBranch R F c D:=by
 classical
 obtain ⟨up,pure,T,tp,fix,ch,κ,u,V,N,model,native,base,recut,inv⟩:=paid
 obtain ⟨x,hx⟩:=NormedSpace.exists_lt_norm ℝ SpaceModel (max r H.R)
 let a:H.FarLabel:=⟨x,(le_max_right _ _).trans_lt hx⟩
 have outer:H.actualTailQuotient a∈eOuter.source:=by rw [origin];exact ⟨a,(le_max_left _ _).trans_lt hx,rfl⟩
 have away:H.actualTailQuotient a∉e.source:=fun h=>Set.disjoint_left.mp dis h outer
 have nonneg:=the_actual_normalized_surface_gravity_on_this_counted_original_ordinary_horizon_component_is_nonnegative R c D up T κ tp ch u V N model e t tt target closed read a away base
 exact ⟨up,pure,T,tp,fix,ch,κ,u,V,N,nonneg,model,native,base,recut,inv⟩

theorem the_same_material_end_atlas_and_its_original_positive_label_periods_exhaust_every_ordinary_normalization_by_the_true_positive_or_zero_sign_of_surface_gravity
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
 (∀c,NonnegativeNormalizedPhysicalPriceOfTheActualCountedOrdinaryBranch R P c (D c) ∨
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
 obtain ⟨D,source,physical,r,rr,t,eOuter,e,out,target,af,inner,sep,dis,core⟩:=
   the_same_original_degree_section_and_its_own_positive_stationary_periods_normalize_the_ordinary_references_while_preserving_each_complete_or_partly_missing_physical_end R onto dyn D₀ owned mixed periods
 refine ⟨D,source,?_,r,rr,t,eOuter,e,out,target,af,inner,sep,dis,core⟩
 intro i
 rcases physical i with h|h
 · obtain ⟨ti,_,tar,cl,rd⟩:=inner i
   exact Or.inl (the_physical_counted_log_end_and_the_genuine_outer_AF_chart_of_the_same_exterior_force_every_normalized_ordinary_surface_gravity_to_be_nonnegative R i (D i) h r (t i) eOuter (e i) out (dis i) ti tar cl rd)
 · exact Or.inr h
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_physical_counted_log_end_and_the_genuine_outer_AF_chart_of_the_same_exterior_force_every_normalized_ordinary_surface_gravity_to_be_nonnegative
#print axioms EMClassification.C30RSeatEnds.the_same_material_end_atlas_and_its_original_positive_label_periods_exhaust_every_ordinary_normalization_by_the_true_positive_or_zero_sign_of_surface_gravity
