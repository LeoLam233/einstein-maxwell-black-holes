import C30RSeatEndsEveryActualZeroGravityReferenceOfOneBareOriginalCompleteEndRosterHasItsOwnStationaryPositiveNormalizedDensityAndTrueFourDimensionalCorotatingMaterialMetricR2
import C30RSeatEndsTheTrueNormalizedExtremeMaterialWriterHasItsOwnEntireAffineStationarySpacetimeActionAndVelocityInTheSingleRotatingAngularCoordinateR2
import C30RSeatEndsTheTrueExtremeCorotatingEndHasAnAllTimeUniformLinearErrorWithAllNativeDerivativesOfItsPhysicalMetricAndFaradayFieldOnEveryFixedSpatialRatioAnnulusR2
import C30RSeatEndsTheCommonMetricReadByEveryPhysicalNormalizedExtremeAnnulusIsPreciselyTheExplicitStaticTimeAndCorotatingAngularModelOfItsOwnOriginalScreenAtEveryGenuineLaunchPoint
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
def ActualCompleteChargedExtremeEndOnThisCountedMaterialReference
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
 (∃T>0,∀y,Φ (y,T)=y) ∧ OriginalActualCorotatingChargedGaussianMetric A Γ Φ ∧
 (let P:=D.P.eval
 let Q:=fun (s:ℝ)(x:↥c.val)=>Φ (x,s)
 let γ:=actualOriginalChargedTangentGramCLM A
 (∀s x,mfderiv PC PC (P s) x (W x)=W (P s x)) ∧
 (∀s t x,P s (Q t x)=Q t (P s x)) ∧ ((∀s x,P s x=x ∧ Q s x=x) ∨ ∃(Ω k:ℝ)(Z:ℝ→↥c.val→↥c.val),
     (0<Ω ∨ 0<k) ∧ (∀s t x,Z (s+t) x=Z s (Z t x)) ∧ (∀x,Z 0 x=x) ∧
     ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×↥c.val=>Z z.1 z.2) ∧
     (∀t x u v,γ (Z t x) (mfderiv PC PC (Z t) x u) (mfderiv PC PC (Z t) x v)=γ x u v) ∧
     (∀t,(∀x,Z t x=x)↔∃n:ℤ,t=(n:ℝ)*(2*Real.pi)) ∧
     (∀t x,P t x=Z (Ω*t) x ∧ Q t x=Z (k*t) x) ∧
     ∀x,(mfderiv RModel PC (fun t=>P t x) 0 (1:ℝ) : Y)=Ω • (mfderiv RModel PC (fun t=>Z t x) 0 (1:ℝ) : Y) ∧
       (mfderiv RModel PC (fun t=>Q t x) 0 (1:ℝ) : Y)=k • (mfderiv RModel PC (fun t=>Z t x) 0 (1:ℝ) : Y))) ∧
 (let G:=fun (x t:ℝ)(θ:↥c.val)=>let y:=Φ (θ,-Real.log x);j (Γ y*x) (t-1/x,y)
 ∃δ>0,∀x∈Ioo (0:ℝ) δ,∀t θ,G x t θ∈H.outside ∧
 (∀s,G x (t+s) (D.P.eval s θ)=H.flow.eval (orientedStationaryTime up s) (G x t θ)) ∧
 (∀s,G x (t+orientedStationaryTime up s) (D.P.eval (orientedStationaryTime up s) θ)=H.flow.eval s (G x t θ)) ∧
 velocity (fun s:ℝ=>G x (t+s) (D.P.eval s θ)) 0=Q.T (G x t θ)) ∧
 (∀(i:↥c.val)(z:SpaceTimeModel),0<axisRead 1 z→chargedGaussianAngleProjection z∈Metric.ball (chartAt Y i i) (A i).d→
 ∀a b:Ix4,actualCorotatingLimitingMetric A Γ W Φ i z a b=
 actualNHDegenerateStaticTimeModel (originalChargedAngularGram (A i).A (chargedGaussianAngleInjection (chargedGaussianAngleProjection z)))
  (Γ ((chartAt Y i).symm (chargedGaussianAngleProjection z))) (axisRead 1 z)
  (chargedNativePhysicalDriftVector (A i).A (Γ ∘ (chartAt Y i).symm) (chargedGaussianAngleProjection z)) (originalLinearPhaseReading (eAxis a)) (originalLinearPhaseReading (eAxis b))) ∧
 ∀(i:↥c.val)(K:Set (ℝ×Y)),IsCompact K→K⊆Ioi (0:ℝ)×ˢ(chartAt Y i).target→
 let S:={w:E|(axisRead 1 w,chargedGaussianAngleProjection w)∈K}
 ∀em:Bool,let b:=if em then H.F else H.g
  let h:=if em then actualCorotatingLimitingFaraday A Γ Φ i else actualCorotatingLimitingMetric A Γ W Φ i
  let g:=fun ε:ℝ=>restMassActualNativeSpacetimeTensorPull (originalChargedScaledCorotatingEvent j i Γ Φ ε) b
  ∃η>0,∀a b:Ix4,∀I:List Ix4,∃C₀≥0,∀ε∈Ioo (0:ℝ) η,∀w∈S,
    |gncActualOrdinaryWord I (fun q=>g ε q a b-h q a b) w|≤C₀*ε

theorem the_same_fixed_extreme_physical_reference_owns_its_explicit_static_end_both_actual_tensors_and_their_uniform_all_order_errors_with_the_original_stationary_angular_generator
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 (F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(c:edgeComponents R.sectionSet)(D:PhysicalReferenceForOneOriginalMark R c)
 (period:∃t>0,∀y∈c.val,F t y=y)
 (cycles:∀base:↥c.val,∀z:NativeChain ↥c.val 1,nativeDel1 ↥c.val z=0→∃v:NativeChain ↥c.val 2,nativeDel2 ↥c.val v=z)
 (basic:ActualStationaryNormalizedDensityAndFourMetricOnThisZeroGravityReference R F c D):
 ActualCompleteChargedExtremeEndOnThisCountedMaterialReference R F c D :=by
 classical
 intro up t tp ch u V N model
 letI:ChartedSpace Y ↥c.val:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
 intro Q j
 obtain ⟨A,owns,g,sg,pg,pdeg,a,neg,bal,gs,gp,pde,tuned,invariant,rad,W,Φ,wr,sm,init,ic,grp,inv,iso,per,static⟩:=basic up t tp ch u V N model
 let Γ:=fun y=>(-a)⁻¹*g y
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

 have motions:=the_true_counted_stationary_action_commutes_with_the_actual_material_flow_of_its_own_stationary_normalized_density_and_generates_at_most_one_effective_axial_circle R c D up t ch u V N model period (cycles (Classical.choice (inferInstance:Nonempty ↥c.val))) A owns Γ gs gp pde invariant W Φ wr sm init ic grp
 have flow:=the_original_stationary_flow_and_its_old_generator_are_read_on_the_true_normalized_degenerate_writer_by_unit_future_time_and_the_very_same_angular_action R c D up t ch u V N model Γ gp gs.continuous invariant Φ motions.2.1
 refine ⟨A,owns,g,sg,pg,pdeg,a,neg,bal,gs,gp,pde,tuned,invariant,rad,W,Φ,wr,sm,init,ic,grp,inv,iso,per,static,motions,flow,?_,?_⟩
 · exact fun i z hz live=>the_common_metric_of_the_original_physical_normalized_zero_gravity_annulus_is_the_explicit_static_time_form_with_the_true_corotating_angular_velocity_in_each_original_launch_chart A owns Γ gs gp pde rad W Φ wr sm init ic grp inv iso static i z hz live
 · exact both_true_fields_of_the_normalized_zero_gravity_material_end_have_a_uniform_linear_error_in_every_four_dimensional_native_jet_for_the_entire_time_line_on_every_finite_positive_ratio_annulus R c up period t tp D ch u V N model A owns Γ gs gp pde rad W Φ wr sm init ic grp inv iso per
/-- Produce the genuine normalized physical collar roster from the bare
original marked exterior. The angular periods are paid before any
ordinary normalization; the two mixed types use their very same original
material choices. The positive-or-zero surface-gravity alternative
belongs to this one complete set of real counted charts. -/
theorem the_bare_original_marked_exterior_has_its_one_counted_physical_end_roster_with_the_original_metric_and_Faraday_field_converging_in_every_spacetime_jet_on_all_times_of_each_normalized_extreme_end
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
      Pairwise (fun i j=>Disjoint (e i).source (e j).source) ∧
      (∀ i,Disjoint (e i).source eOuter.source) ∧
      ∃ b>Real.log r,
        (∀ a≥b,IsClosed {q:Q | q∈eOuter.source ∧ a≤(eOuter q).1}) ∧
        ∀ a≥b,∀ c : I→ℝ,(∀ i,-Real.log (t i)<c i) →
          IsCompact (c30rTod5ActualLogStrictDeep eOuter a ∪ ⋃ i,c30rTod5ActualLogStrictDeep (e i) (c i))ᶜ := by
  classical
  obtain ⟨R,onto,P,k,U,b,uo,du,ui,dyn,read,act,B,D₀,own₀,meas,periods,D,owned,original,rates,r,rr,t,outer,inner,os,ot,outerRead,ins,apart,sep,d,dr,oc,late⟩:=
    the_same_bare_original_stationary_exterior_has_a_genuine_stationary_normalized_density_and_its_true_co_rotating_four_metric_on_every_zero_gravity_material_reference_of_its_complete_counted_roster H core z₀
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
    fun c=>the_same_fixed_extreme_physical_reference_owns_its_explicit_static_end_both_actual_tensors_and_their_uniform_all_order_errors_with_the_original_stationary_angular_generator R P c (D c) (periods c) (book.2.2.1 c) (rates c),
    r,rr,t,outer,inner,os,ot,outerRead,ins,apart,sep,d,dr,oc,late⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_bare_original_marked_exterior_has_its_one_counted_physical_end_roster_with_the_original_metric_and_Faraday_field_converging_in_every_spacetime_jet_on_all_times_of_each_normalized_extreme_end
