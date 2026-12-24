import C30RTod5TheBareOriginalMarkedExteriorHasTheSameCountedPhysicalAnglesAndActualPositiveReturnOnEveryComponentIncludingTheWholeMixedOnesR4
import C30RSeatEndsTheActualAFRoofAndEachCountedOrdinaryLogarithmicEndOfTheAlreadyNormalizedPhysicalRosterExcludeAllNegativeSurfaceGravitiesWithoutASeparatelySuppliedFarOrbit

namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology
open EMClassification ClassificationInput Tod4 WedgeEdge
open scoped Topology Manifold ContDiff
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
theorem c30rTod5_the_one_original_end_roster_keeps_its_actual_positive_mixed_returns_and_nonnegative_ordinary_normalizations_together_and_the_same_future_measured_missing_sectors_and_their_true_middle_angle_tags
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
  obtain ⟨R,onto,F,k,U,b,uo,du,ui,dyn,read,act,B,D,owned,measured,one,prices,periods⟩:=
    c30rTod5_the_bare_original_marked_exterior_pays_the_actual_F_return_for_every_original_angle_component_without_changing_R20_and_the_same_future_measured_missing_sectors_and_their_true_middle_angle_tags H core z₀
  refine ⟨R,onto,F,k,U,b,uo,du,ui,dyn,read,act,B,D,owned,measured,periods,?_⟩
  exact the_same_material_end_atlas_and_its_original_positive_label_periods_exhaust_every_ordinary_normalization_by_the_true_positive_or_zero_sign_of_surface_gravity
    R onto dyn D owned (fun c _=>⟨one c,prices c⟩) (fun c _ _=>periods c)

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod5_the_one_original_end_roster_keeps_its_actual_positive_mixed_returns_and_nonnegative_ordinary_normalizations_together_and_the_same_future_measured_missing_sectors_and_their_true_middle_angle_tags