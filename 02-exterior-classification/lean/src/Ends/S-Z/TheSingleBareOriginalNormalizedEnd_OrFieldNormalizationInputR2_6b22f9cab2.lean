import C30RTod5TheBareOriginalExteriorHasOneActualNonnegativeNormalizedEndRosterAndKeepsEveryGenuineMixedReferenceR5
import C30RSeatEndsTheSameOriginalCountedZeroGravityExponentialHasItsRealNormalizedDensityRadialEndModelOnEveryTimeRadiusAndAngularTangentPairR2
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

/-- Produce the genuine normalized physical collar roster from the bare
original marked exterior. The angular periods are paid before any
ordinary normalization; the two mixed types use their very same original
material choices. The positive-or-zero surface-gravity alternative
belongs to this one complete set of real counted charts. -/
theorem the_same_bare_original_stationary_exterior_produces_its_full_counted_normalized_roster_and_the_actual_density_radius_model_of_every_genuine_zero_gravity_reference_in_that_very_roster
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
 (∀c,ActualRadialNormalizationOnTheOwnedZeroGravityReference R P c (D c)) ∧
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
  obtain ⟨R,onto,P,k,U,b,uo,du,ui,dyn,read,act,B,D₀,own₀,meas,periods,D,owned,original,r,rr,t,outer,inner,os,ot,outerRead,ins,apart,sep,d,dr,oc,late⟩:=
    c30rTod5_the_one_original_end_roster_keeps_its_actual_positive_mixed_returns_and_nonnegative_ordinary_normalizations_together_and_the_same_future_measured_missing_sectors_and_their_true_middle_angle_tags H core z₀
  let I:=edgeComponents R.sectionSet
  let lo:=fun i:I=>-Real.log (t i)
  letI : Finite I := (H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).1.to_subtype
  have paid:ActualR20OwnCountedEndBoundaryHomology R outer inner d t:=by
    unfold ActualR20OwnCountedEndBoundaryHomology
    exact the_same_actual_outer_and_inner_log_charts_pay_the_original_boundary_homology_before_either_maximal_graph
      (I:=I) (Y:=fun i:I=>↥i.val) H outer inner (Real.log r) d lo dr.le ot
      (fun i=>(ins i).2.2.1) (fun a ha=>oc a ha.le) (fun i=>(ins i).2.2.2.1)
      apart sep (late (d+1) (lt_add_one _).le (fun i=>lo i+1) (fun _=>lt_add_one _))
  obtain ⟨_,_,_,_,book⟩:=paid
  have sc:=each_actual_original_R20_angle_is_simply_connected_from_its_own_smooth_atlas_and_original_mod_two_fillings R book.2.2.1
  exact ⟨R,onto,P,k,U,b,uo,du,ui,dyn,read,act,B,D₀,own₀,meas,periods,D,owned,original,
    fun c=>the_same_counted_zero_gravity_exponential_and_its_own_true_mod_two_angular_fillings_pay_the_actual_density_radius_metric_on_all_spacetime_columns R P sc c (D c),
    r,rr,t,outer,inner,os,ot,outerRead,ins,apart,sep,d,dr,oc,late⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_bare_original_stationary_exterior_produces_its_full_counted_normalized_roster_and_the_actual_density_radius_model_of_every_genuine_zero_gravity_reference_in_that_very_roster
