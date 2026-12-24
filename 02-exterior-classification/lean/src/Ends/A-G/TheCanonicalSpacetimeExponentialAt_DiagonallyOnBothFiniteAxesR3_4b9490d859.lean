import C30RSeatEndsTheCommonMarkedMaterialMiddleOfAnActualPartlyMissingComponentSendsEveryGenuinePositiveNormalEventThroughTheOriginalClockWithItsOwnMeasuredMultiplierR2
import TOD6_OTHER_END_ACTUAL_C30R_THE_STATIONARY_ACTION_OF_THE_ORIGINAL_LORENTZ_METRIC_IS_A_TRUE_GROUP_ON_ORIGINAL_TANGENT_PHASES_AND_COMMUTES_WITH_POSITIVE_VELOCITY_SCALING
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
/-- The total value on a failed launch is the original foot. When
transporting an inverse room on a signed axis, this convention is
equivariant too; genuine flight is still proved and reported separately. -/
theorem the_original_stationary_isometry_transports_the_actual_geodesic_flight_domain_both_ways_and_the_total_physical_exponential_agrees_on_its_whole_signed_room
 (H:ClassificationInput (M:=M) (S:=S))(t:ℝ)(z:M×SpaceTimeModel):
 ((∃p,H.Flight 1 (H.stationaryPhase t z) p)↔∃p,H.Flight 1 z p) ∧
 H.actualExpBase (H.stationaryPhase t z)=H.flow.eval t (H.actualExpBase z):=by
 classical
 obtain ⟨comp,_,zero⟩:=H.the_true_stationary_action_on_original_physical_phases_composes_with_the_original_time_sum_and_commutes_with_rescaling_the_physical_velocity
 have back:H.stationaryPhase (-t) (H.stationaryPhase t z)=z:=by rw [comp,neg_add_cancel,zero]
 have flights:((∃p,H.Flight 1 (H.stationaryPhase t z) p)↔∃p,H.Flight 1 z p):=by
   constructor
   · rintro ⟨p,fl⟩
     have f:=H.stationaryPhase_flight (-t) fl;rw [back] at f
     exact ⟨_,f⟩
   · rintro ⟨p,fl⟩;exact ⟨_,H.stationaryPhase_flight t fl⟩
 refine ⟨flights,?_⟩
 by_cases existsFlight:∃p,H.Flight 1 z p
 · obtain ⟨p,fl⟩:=existsFlight
   unfold ClassificationInput.actualExpBase
   rw [H.actualExpPhase_eq_of_true_flight fl,H.actualExpPhase_eq_of_true_flight (H.stationaryPhase_flight t fl)]
   rfl
 · have no(u:M×SpaceTimeModel)(noLaunch:¬∃v,H.Flight 1 u v):H.actualExpBase u=u.1:=by
     change (H.actualExpPhase u).1=u.1
     unfold ClassificationInput.actualExpPhase
     split
     · rename_i yes;exact False.elim (noLaunch yes)
     · rfl
   rw [no _ existsFlight,no _ (fun yes=>existsFlight (flights.mp yes))];rfl

/-- The same old return on its own angular mark, with its own observed
normals. An orbit exists (or not) on exactly the same subset after
transport, and the signed chart values transform without a wedge or
new nondegeneracy hypothesis. -/
theorem the_actual_positive_angular_return_on_one_reached_original_mark_moves_its_entire_signed_normal_exponential_by_the_measured_reciprocal_scale
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 (H:ClassificationInput (M:=M) (S:=S))(B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
 (h:H.originalPhysicalSeparatedDoubleSurface→ℝ)(m:H.originalPhysicalSeparatedDoubleSurface)(T a:ℝ)
 (point:H.flow.eval T m.val.point=m.val.point)
 (legs:H.framePush T m.val.point ((B m).gaugedOutgoing (h m))=a • (B m).gaugedOutgoing (h m) ∧
       H.framePush T m.val.point ((B m).gaugedIncoming (h m))=a⁻¹ • (B m).gaugedIncoming (h m)):
 let q:=fun z:H.originalPhysicalSeparatedDoubleSurface=>z.val.point
 let phase:=originalCornerNormalPhase q (fun z=>(B z).gaugedOutgoing (h z)) (fun z=>(B z).gaugedIncoming (h z))
 ∀x y:ℝ,((∃p,H.Flight 1 (phase m (a*x) (a⁻¹*y)) p)↔ ∃p,H.Flight 1 (phase m x y) p) ∧
 H.actualExpBase (phase m (a*x) (a⁻¹*y))=H.flow.eval T (H.actualExpBase (phase m x y)):=by
 intro q phase x y
 have ew:H.stationaryPhase T (phase m x y)=phase m (a*x) (a⁻¹*y):=by
   apply Prod.ext
   · exact point
   · change H.framePush T m.val.point (x • (B m).gaugedOutgoing (h m)+y • (B m).gaugedIncoming (h m))=_
     rw [map_add,map_smul,map_smul,legs.1,legs.2,smul_smul,smul_smul]
     rw [mul_comm x a,mul_comm y a⁻¹];rfl
 have law:=the_original_stationary_isometry_transports_the_actual_geodesic_flight_domain_both_ways_and_the_total_physical_exponential_agrees_on_its_whole_signed_room H T (phase m x y)
 rwa [ew] at law
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_stationary_isometry_transports_the_actual_geodesic_flight_domain_both_ways_and_the_total_physical_exponential_agrees_on_its_whole_signed_room
#print axioms EMClassification.C30RSeatEnds.the_actual_positive_angular_return_on_one_reached_original_mark_moves_its_entire_signed_normal_exponential_by_the_measured_reciprocal_scale
