import C30RTod5TheActualCountedZeroGravityMaterialWriterAlreadySuppliesItsOwnPositiveSmoothStationarySolenoidalAngularDensityR3
import C30RSeatEndsOneAndTheSameCountedChargedGaussianMetricHasItsActualFullFourDimensionalCorotatingEndModelUnderTheComposedPhysicalJacobianR5
import C30RSeatEndsTheMaterialDriftOfTheOriginalChargedZeroGravityHorizonReturnsOnItsWholeAngularBodyAtARealPositiveTimeWithoutAssumingAnAngularCircleR2
import C30RSeatEndsTheSingleBareOriginalNormalizedEndRosterOwnsItsPhysicalDegenerateRadialModelsWithNoExtraCompactnessTopologyOrFieldNormalizationInputR2
import C30RTod5TheSameTrueCountedDegenerateHorizonHasOneEverywherePositiveSmoothSolenoidalAngularDensityBeforeStationaryAveragingR2
import C30RTod5TheActualChargedTrialBookRetainsItsLiteralPhysicalScreenGramAndTheDualEquationOfItsOwnCurrentR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology
open EMClassification ClassificationInput Tod4 WedgeEdge
open scoped Topology Manifold ContDiff
open EMClassification.Tod3.SpinObstruction.C30RSeatSpin
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
def ActualStationaryNormalizedDensityAndFourMetricOnThisZeroGravityReference
 {H:ClassificationInput (M:=M) (S:=S)}[T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 (R:OriginalC30RSignedDegreeSection H)(F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
 (c:edgeComponents R.sectionSet)(D:PhysicalReferenceForOneOriginalMark R c):Prop:=
 ∀ (up:Bool)(t:ℝ)(_ :0<t)(ch:ChartedSpace Y ↥c.val)(u:↥c.val→ℝ)
   (V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w)),
 ActualNativeCofinalNormalizedChargedGaussianModel R F c up t ch D.P u V N 0→
 letI:=ch
 let Q:=if up then H else H.horizonTimeReverse
 let j:=fun (r:ℝ)(w:ℝ×↥c.val)=>Q.actualExpBase (V w,r • N w)
 ∃A:(i:↥c.val)→OriginalNativeChargedHorizonRoom H j i,
 (∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A) ∧
 ∃g:↥c.val→ℝ,ContMDiff PC RModel ∞ g ∧ (∀x,0<g x) ∧ ActualOriginalScreenSolenoidalDensity A g ∧
 ∃a₀:ℝ,a₀<0 ∧ (∀ i y,y∈Metric.ball (chartAt Y i i) (A i).d→
   actualNativeHorizonWrittenBalance (A i).A (g ∘ (chartAt Y i).symm) y=a₀) ∧
 let Γ:=fun y=>(-a₀)⁻¹*g y
 ContMDiff PC RModel ∞ Γ ∧ (∀x,0<Γ x) ∧ ActualOriginalScreenSolenoidalDensity A Γ ∧
 (∀ i y,y∈Metric.ball (chartAt Y i i) (A i).d→actualNativeHorizonWrittenBalance (A i).A (Γ ∘ (chartAt Y i).symm) y= -1) ∧
 (∀s x,Γ (D.P.eval s x)=Γ x) ∧ OriginalRadiallyNormalizedMetricOfTheSameDegenerateHorizon A Γ ∧
 ∃(W:(y:↥c.val)→TangentSpace PC y)(Φ:↥c.val×ℝ→↥c.val),
 (∀i y:↥c.val,y∈(chartAt Y i).source→chartAt Y i y∈Metric.ball (chartAt Y i i) (A i).d→
 mfderiv PC PC (chartAt Y i) y (W y)=chargedNativePhysicalDriftVector (A i).A (Γ ∘ (chartAt Y i).symm) (chartAt Y i y)) ∧
 ContMDiff (ModelWithCorners.prod PC RModel) PC ∞ Φ ∧ (∀x,Φ (x,0)=x) ∧
 (∀x,IsMIntegralCurve (fun s=>Φ (x,s)) W) ∧ (∀x s t,Φ (x,s+t)=Φ (Φ (x,s),t)) ∧
 (∀s x,Γ (Φ (x,s))=Γ x) ∧
 (∀s x,∀u v:TangentSpace PC x,actualOriginalChargedTangentGram A (Φ (x,s))
  (mfderiv PC PC (fun z=>Φ (z,s)) x u) (mfderiv PC PC (fun z=>Φ (z,s)) x v)=actualOriginalChargedTangentGram A x u v) ∧
 (∃T>0,∀y,Φ (y,T)=y) ∧ OriginalActualCorotatingChargedGaussianMetric A Γ Φ

theorem the_same_counted_physical_zero_gravity_end_has_its_own_stationary_normalized_density_genuine_periodic_material_flow_and_co_rotating_original_metric
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 (F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(c:edgeComponents R.sectionSet)(D:PhysicalReferenceForOneOriginalMark R c)
 (period:∃t>0,∀y∈c.val,F t y=y)
 (cycles:∀base:↥c.val,∀z:NativeChain ↥c.val 1,nativeDel1 ↥c.val z=0→∃v:NativeChain ↥c.val 2,nativeDel2 ↥c.val v=z)
 (radial:ActualRadialNormalizationOnTheOwnedZeroGravityReference R F c D):
 ActualStationaryNormalizedDensityAndFourMetricOnThisZeroGravityReference R F c D:=by
 classical
 intro up t tp ch u V N model
 letI:ChartedSpace Y ↥c.val:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
 intro Q j
 obtain ⟨A,owns,rates⟩:=radial up t tp ch u V N model
 obtain ⟨x,hx⟩:=c.property
 have cx:connectedComponent x=c.val:=hx
 have geom:=(H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 x
 letI:CompactSpace ↥c.val:=isCompact_iff_compactSpace.mp (cx ▸ geom.2.1)
 letI:Nonempty ↥c.val:=⟨⟨x,cx ▸ mem_connectedComponent⟩⟩
 letI:T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
 letI:T2Space (edgeOf R.sectionSet):=inferInstanceAs (T2Space (edgeOf R.sectionSet))
 letI:T2Space ↥c.val:=inferInstanceAs (T2Space ↥c.val)
 letI:ConnectedSpace ↥c.val:=isConnected_iff_connectedSpace.mp (cx ▸ geom.2.2.1)
 letI:SecondCountableTopology ↥c.val:=ChartedSpace.secondCountable_of_sigmaCompact Y (M:=↥c.val)
 letI:MeasurableSpace ↥c.val:=borel _
 letI:BorelSpace ↥c.val:=⟨rfl⟩
 obtain ⟨g,gs,gp,invariant,pde⟩:=c30rTod5_the_original_zero_gravity_counted_end_has_its_own_C_infinity_positive_stationary_solenoidal_density_on_its_actual_angle R c D up t ch u V N model period A owns
 obtain ⟨a,neg,balance,ns,np,npde,renorm,rad⟩:=rates g gs gp pde
 let Γ:=fun x=>(-a)⁻¹*g x
 have inv(s:ℝ)(x:↥c.val):Γ (D.P.eval s x)=Γ x:=congrArg (fun y:ℝ=>(-a)⁻¹*y) (invariant s x)
 obtain ⟨W,Φ,wr,sm,init,curve,grp,den,iso,metric⟩:=
   the_genuine_original_einstein_maxwell_zero_gravity_screen_and_its_positive_solenoidal_density_give_its_own_complete_isometric_material_flow_and_its_full_corotating_metric_on_the_actual_composed_spacetime_jacobian A owns Γ ns np npde rad
 obtain ⟨T,Tp,fix⟩:=the_real_material_drift_of_the_same_intrinsic_zero_gravity_screen_returns_to_every_true_angular_label_at_one_common_positive_time A owns Γ ns np npde W Φ wr sm init curve grp (cycles (Classical.choice (inferInstance:Nonempty ↥c.val)))
 exact ⟨A,owns,g,gs,gp,pde,a,neg,balance,ns,np,npde,renorm,inv,rad,W,Φ,wr,sm,init,curve,grp,den,iso,⟨T,Tp,fix⟩,metric⟩
/-- Produce the genuine normalized physical collar roster from the bare
original marked exterior. The angular periods are paid before any
ordinary normalization; the two mixed types use their very same original
material choices. The positive-or-zero surface-gravity alternative
belongs to this one complete set of real counted charts. -/
theorem the_same_bare_original_stationary_exterior_has_a_genuine_stationary_normalized_density_and_its_true_co_rotating_four_metric_on_every_zero_gravity_material_reference_of_its_complete_counted_roster
 (H:ClassificationInput (M:=M) (S:=S))(core:H.OriginalMarkedCofinalCore)(z₀:H.FarLabel) :
 ∃R:OriginalC30RSignedDegreeSection H,(∀q:OrbitSpace H.flow H.outside,∃z:R.sectionSet,H.actualOrbitProjection z.val=q) ∧
 let E:=edgeOf R.sectionSet;let X:=H.originalPhysicalSeparatedDoubleSurface
 ∃(P:ℝ→E→E)(k:E→Bool×(M×SpaceTimeModel))(U:Set E)(b:U→X),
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
 (∀c,ActualStationaryNormalizedDensityAndFourMetricOnThisZeroGravityReference R P c (D c)) ∧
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
          IsCompact (c30rTod5ActualLogStrictDeep eOuter a ∪ ⋃ i,c30rTod5ActualLogStrictDeep (e i) (c i))ᶜ := by
  classical
  obtain ⟨R,onto,P,k,U,b,uo,du,ui,dyn,read,act,B,D₀,own₀,meas,periods,D,owned,original,rates,r,rr,t,outer,inner,os,ot,outerRead,ins,apart,sep,d,dr,oc,late⟩:=
    the_same_bare_original_stationary_exterior_produces_its_full_counted_normalized_roster_and_the_actual_density_radius_model_of_every_genuine_zero_gravity_reference_in_that_very_roster H core z₀
  let I:=edgeComponents R.sectionSet
  let lo:=fun i:I=>-Real.log (t i)
  letI : Finite I := (H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).1.to_subtype
  have paid:ActualR20OwnCountedEndBoundaryHomology R outer inner d t:=by
    unfold ActualR20OwnCountedEndBoundaryHomology
    exact the_same_actual_outer_and_inner_log_charts_pay_the_original_boundary_homology_before_either_maximal_graph
      (I:=I) («Y»:=fun i:I=>↥i.val) H outer inner (Real.log r) d lo dr.le ot
      (fun i=>(ins i).2.2.1) (fun a ha=>oc a ha.le) (fun i=>(ins i).2.2.2.1)
      apart sep (late (d+1) (lt_add_one _).le (fun i=>lo i+1) (fun _=>lt_add_one _))
  obtain ⟨_,_,_,_,book⟩:=paid
  exact ⟨R,onto,P,k,U,b,uo,du,ui,dyn,read,act,B,D₀,own₀,meas,periods,D,owned,original,
    fun c=>the_same_counted_physical_zero_gravity_end_has_its_own_stationary_normalized_density_genuine_periodic_material_flow_and_co_rotating_original_metric R P c (D c) (periods c) (book.2.2.1 c) (rates c),
    r,rr,t,outer,inner,os,ot,outerRead,ins,apart,sep,d,dr,oc,late⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_bare_original_stationary_exterior_has_a_genuine_stationary_normalized_density_and_its_true_co_rotating_four_metric_on_every_zero_gravity_material_reference_of_its_complete_counted_roster
