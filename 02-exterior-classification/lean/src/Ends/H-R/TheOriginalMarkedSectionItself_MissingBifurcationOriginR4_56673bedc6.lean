import C30RSeatEndsTheOriginalMixedComponentWithARealReturnOwnsOnEachLogarithmicHalfOneOpenPeriodicElectrovacuumGaussianSourceWithItsActualNonaffinityAndMaterialZeroTimeReferenceR4
import C30RSeatEndsTheTruePeriodOnEachGenuineMixedComponentWithMissingOriginsHasOneCommonStrictPhysicalBoostAndItsRealAffineHalfRaysHaveThatSameLogarithmicClockR3
import TOD6_OTHER_END_ACTUAL_C30R_EVERY_ORIGINAL_STATIONARY_ORBIT_IN_THE_ENTIRE_OUTER_COMMUNICATION_DOMAIN_INTERSECTS_THE_SAME_DISTINGUISHED_SMOOTH_ACAUSAL_SECTION_FROM_THE_ORIGINAL_CUT_BY_THE_SIGNED_DEGREE_AT_ITS_OWN_TARGET_TEST_R2
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- Original C30R §5 through the hypotheses of the periodic null-sheet
jet calculation: no external periodic clock, angular isometry, local
formal metric, null ray or collection of assigned component endpoints
is supplied. Real spacetimes lacking some bifurcation origins are allowed.
All genuine compact missing strata stay distinct from the actual attained
origin map. No extraneous events have been added to H. -/
theorem the_same_raw_acausal_degree_one_section_meeting_every_true_stationary_orbit_itself_produces_the_physical_period_and_both_true_periodic_Gaussian_sources_on_either_side_of_all_its_missing_origins
    (H:ClassificationInput (M:=M) (S:=S))(core:H.OriginalMarkedCofinalCore)(z₀:H.FarLabel):
    ∃R:OriginalC30RSignedDegreeSection H,
      (∀q:OrbitSpace H.flow H.outside,∃z:R.sectionSet,H.actualOrbitProjection z.val=q) ∧
      let E:=edgeOf R.sectionSet;let X:=H.originalPhysicalSeparatedDoubleSurface
      ∃(P:ℝ→E→E)(k:E→Bool×(M×SpaceTimeModel))(U:Set E)(b:U→X),
        IsOpen U ∧ doubleEdgeOf R⊆U ∧ (∀s y,P s y∈U↔y∈U) ∧ NativeMixedLabelDynamics R P k U b ∧
        (∀y:U,∀n:X,H.OriginalSignedCutRayOrigin (k y.val).1 (k y.val).2 n.val↔n=b y) ∧
        (∀y:U,∀s,∀z:U,z.val=P s y.val→b z=H.originalDoubleKillingLabel s (b y)) ∧
        ∃B:(m:X)→H.ActualDoubleAxisMark m.val,∀c:edgeComponents R.sectionSet,
         (c.val∩U).Nonempty→(c.val\U).Nonempty→
          ∃T a κ:ℝ,0<T ∧ 1<a ∧ 0<κ ∧ κ=Real.log a/T ∧ Real.exp (κ*T)=a ∧
            (∀y∈c.val,P T y=y) ∧
            (∀y:U,y.val∈c.val→let m:=b y;let p:=m.val.point
              H.originalDoubleKillingLabel T m=m ∧ ∀u:ℝ,0<u→
                H.framePush T p ((B m).gaugedOutgoing u)=a • (B m).gaugedOutgoing u ∧
                H.framePush T p ((B m).gaugedIncoming u)=a⁻¹ • (B m).gaugedIncoming u ∧
                2*H.g p (H.framePush T p ((B m).gaugedOutgoing u)) ((B m).gaugedIncoming u)=a) ∧
            ∃K V:Bool→Set E,c.val\U=K true∪K false ∧ Disjoint (K true) (K false) ∧ Disjoint (V true) (V false) ∧
              ∀up,IsCompact (K up) ∧ K up⊆V up ∧ IsOpen (V up) ∧ V up⊆c.val ∧
                (∀y∈V up,y.val.point∈(if up then H.Hplus else H.Hminus)) ∧
                ∃inv:∀s y,y∈V up→P s y∈V up,OriginalMixedArmOwnsItsActualGaussianHalf R P k up (V up) inv T a:=by
  classical
  obtain ⟨R,meets⟩:=H.the_original_marked_cut_already_produces_one_actual_mixed_smooth_acausal_section_meeting_every_stationary_orbit_of_the_entire_domain core z₀
  refine ⟨R,meets,?_⟩
  intro E X
  obtain ⟨P,k,U,b,uo,cover,ui,dyn,orig,act,components⟩:=
    every_nontrivial_incompletely_attained_mixed_component_of_the_original_degree_section_has_one_physical_expanding_period_one_common_positive_surface_gravity_and_the_full_actual_affine_half_rays_on_both_missing_sides R z₀.val z₀.property
  let B:=(fun m:X=>(H.both_genuine_normalized_axes_at_each_actual_separated_double_corner_own_their_original_positive_interior_side_and_canonical_physical_columns m.val m.property.1 m.property.2).some)
  refine ⟨P,k,U,b,uo,cover,ui,dyn,orig,act,B,?_⟩
  intro c present missing
  obtain ⟨T,tp,fix,_,gain⟩:=components c present missing
  obtain ⟨a,κ,gt,kp,kr,price,pair,K,V,missingCover,disK,disV,openSide⟩:=gain B
  refine ⟨T,a,κ,tp,gt,kp,kr,price,fix,pair,K,V,missingCover,disK,disV,?_⟩
  intro up
  obtain ⟨compact,sub,op,whole,inv,correct,old⟩:=openSide up
  refine ⟨compact,sub,op,whole,correct,inv,?_⟩
  apply the_original_mixed_periodic_half_supplies_one_open_four_dimensional_source_for_all_real_logarithmic_times_with_the_genuine_original_g_and_F_periodic_and_the_actual_zero_time_reference_unchanged R dyn up (V up) op inv correct T a tp gt (fun y hy=>fix y (whole hy))
  intro y
  simpa only [←kr] using old y.val y.property
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_raw_acausal_degree_one_section_meeting_every_true_stationary_orbit_itself_produces_the_physical_period_and_both_true_periodic_Gaussian_sources_on_either_side_of_all_its_missing_origins
