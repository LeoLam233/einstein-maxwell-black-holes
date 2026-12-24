import C30RTod6EveryInteriorPointInAGenuineFiniteRindlerCollarRecentersOnTheSameMeasuredSpacetimeEventAndClockWithItsExactOriginalMetricInBothNullRulers
import C30RTod6TheSameFutureNormalAndAffineTimeObserverHaveIdenticalAnglesInTheTwoPhysicalRadiusAndAngularCentersAndPayOneAnnularSlopePrice

namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric Matrix ContinuousLinearMap ClassificationInput Tod4 Tod3.ChartCovariance Tod3.StationaryRicci Tod3.RestHarmonic Tod3.SpinClifford
open scoped BigOperators Topology Matrix ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)

def c30rTod6TrueRindlerSpatialRecenter (r:ℝ)(b:Ω)(x:V):V:=
 (b.1 • endUnitAxis 1+b.2 • endUnitAxis 2)+r • x

private theorem tod6_full_recenter_on_graph_event (r:ℝ)(b:Ω)(x:V)(t:ℝ):
 c30rTod6TrueRindlerAffineRecenter r b (actualAxisRepack.symm (t,x))=
 actualAxisRepack.symm (t,c30rTod6TrueRindlerSpatialRecenter r b x):=by
 let S:=c30rTod6TrueRindlerSpatialRecenter r b x
 have s0:S 0=r*x 0:=by simp [S,c30rTod6TrueRindlerSpatialRecenter,endUnitAxis]
 have s1:S 1=b.1+r*x 1:=by simp [S,c30rTod6TrueRindlerSpatialRecenter,endUnitAxis]
 have s2:S 2=b.2+r*x 2:=by simp [S,c30rTod6TrueRindlerSpatialRecenter,endUnitAxis]
 obtain ⟨q0,q1,q2,q3⟩:=c30rTod6_the_true_affine_change_of_rindler_center_leaves_the_original_time_slot_fixed_and_affinely_rescales_only_its_three_spatial_slots r b (actualAxisRepack.symm (t,x))
 apply PiLp.ext;intro i;fin_cases i
 · exact q0
 · exact q1.trans s0.symm
 · exact q2.trans s1.symm
 · exact q3.trans s2.symm

private theorem tod6_true_same_height_differential_in_recentered_spatial_units
 (r:ℝ)(b:Ω)(u:V→ℝ)(x:V)(du:DifferentiableAt ℝ u (c30rTod6TrueRindlerSpatialRecenter r b x)):
 let S:=c30rTod6TrueRindlerSpatialRecenter r b
 let v:=u∘S
 ∀i:Ix3,actualGraphVerticalPhysicalSlope v (actualGraphTiltedRepackImmersion v x) i=
 r*actualGraphVerticalPhysicalSlope u (actualGraphTiltedRepackImmersion u (S x)) i:=by
 intro S v i
 let D:=r • ContinuousLinearMap.id ℝ V
 have ds:HasFDerivAt S D x:=D.hasFDerivAt.const_add (b.1 • endUnitAxis 1+b.2 • endUnitAxis 2)
 have der:fderiv ℝ v x=(fderiv ℝ u (S x)).comp D:=(du.hasFDerivAt.comp x ds).fderiv
 unfold actualGraphVerticalPhysicalSlope actualGraphTiltedRepackImmersion
 rw [ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply]
 change (fderiv ℝ v x) ((EuclideanSpace.basisFun (Fin 3) ℝ) i)=r*((fderiv ℝ u (S x)) ((EuclideanSpace.basisFun (Fin 3) ℝ) i))
 rw [der,ContinuousLinearMap.comp_apply]
 simp [D,map_smul,smul_eq_mul]

/-- Evaluate the actual maximal filling at its original event or in the smaller
physical Rindler cylinder centered at that radius and angular foot. The two
conformal metrics, the height, its true differential, the observer and the
unit normal are all fixed by the original quantities. Thus a bound measured
at the center proves the very same angle bound in the unaltered annulus. -/
theorem c30rTod6_the_center_angle_in_the_true_moving_rindler_zoom_is_the_original_maximal_graph_angle_at_that_same_cut_point_with_its_own_differential
 {M:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
 (X:E→M)(h:MetricField M)(μ ν κ ε r:ℝ)(rp:0<r)(a b:Ω)(u:V→ℝ)(x:V)
 (du:DifferentiableAt ℝ u (c30rTod6TrueRindlerSpatialRecenter r b x)):
 let S:=c30rTod6TrueRindlerSpatialRecenter r b
 let v:=u∘S
 let G:=c30rTod6OriginalPhysicalPositiveZoom X h μ ν κ ε a
 let H:=c30rTod6OriginalPhysicalPositiveZoom X h μ ν κ (ε*r) (a+ε • b)
 let z:=actualGraphTiltedRepackImmersion u (S x)
 let w:=actualGraphTiltedRepackImmersion v x
 let p:=actualGraphVerticalPhysicalSlope u
 let q:=actualGraphVerticalPhysicalSlope v
 IsUnit (G z).det→0<stationaryGraphPressure G p z→0<graphActualClockSquare G (axisRead 0) z→
 c30rTod6TrueRindlerAffineRecenter r b w=z ∧
 stationaryGraphPressure H q w=r^2*stationaryGraphPressure G p z ∧
 stationaryGraphNormalCoord H q w 0=r*stationaryGraphNormalCoord G p z 0 ∧
 graphActualClockSquare H (axisRead 0) w=r^2*graphActualClockSquare G (axisRead 0) z ∧
 -chartB H w (stationaryGraphNormalCoord H q w) (graphActualTemporalObserver H (axisRead 0) w)=
 -chartB G z (stationaryGraphNormalCoord G p z) (graphActualTemporalObserver G (axisRead 0) z):=by
 intro S v G H z w p q det pr clock
 have ev:c30rTod6TrueRindlerAffineRecenter r b w=z:=tod6_full_recenter_on_graph_event r b x (v x)
 have form(i k:Ix4):H w i k=(if i=0 then r⁻¹ else 1)*G z i k*(if k=0 then r⁻¹ else 1):=by
   have old:=c30rTod6_recentring_the_true_finite_angular_and_radial_observer_uses_the_same_original_tensor_and_only_the_explicit_conformal_and_spatial_ruler_factors X h μ ν κ ε r a b w i k
   change H w i k=r⁻¹^2*c30rTod6TrueRindlerRecenterSlot r i*c30rTod6TrueRindlerRecenterSlot r k*G (c30rTod6TrueRindlerAffineRecenter r b w) i k at old
   rw [ev] at old
   rw [old]
   by_cases hi:i=0 <;> by_cases hk:k=0 <;> simp only [c30rTod6TrueRindlerRecenterSlot,hi,hk,if_true,if_false] <;> field_simp [rp.ne'] <;> ring
 exact ⟨ev,c30rTod6_recentring_an_interior_point_at_its_true_radial_scale_and_angular_foot_preserves_the_entire_measured_time_angle_of_its_own_geometric_maximal_graph r rp G H z w p q det form (tod6_true_same_height_differential_in_recentered_spatial_units r b u x du) pr clock⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_center_angle_in_the_true_moving_rindler_zoom_is_the_original_maximal_graph_angle_at_that_same_cut_point_with_its_own_differential
