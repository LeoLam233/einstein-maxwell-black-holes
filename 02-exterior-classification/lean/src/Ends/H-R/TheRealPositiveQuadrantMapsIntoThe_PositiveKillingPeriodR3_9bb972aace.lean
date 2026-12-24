import C30RSeatEndsTheLiteralPhysicalPullbackThroughThePositiveLogQuadrantHasTheFourActualNullAndAngularColumnsOnItsOriginalSpacetimeMapR4
import C30RSeatEndsOneEntireRealStationaryPeriodOfActualSmoothSignedFourDimensionalRoomsOpensOneGeometricTubeForEveryTimeAndKeepsEveryOriginalMetricAndMaxwellRowR4
import TOD6_OTHER_END_ACTUAL_C30R_THE_SAME_FOUR_ORIGINAL_GAUSSIAN_NULL_COORDINATES_READ_THE_SIGNED_TRANSVERSE_EXPONENTIAL_RADIUS_AND_BOTH_HORIZON_LABELS_ON_A_RADIALLY_CONVEX_OPEN_ROOM_R2
import TOD2_CORNER_GNC_ACTUAL_COMPLETED_QUADRANT_BOOST_PERIOD_R10
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.RestHarmonic WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- The logarithmic normal chart itself has no critical point anywhere
A>0. At B=0 the Jacobian is still nonsingular because A is nonzero;
at A=0 no immersion into the original spacetime is asserted. -/
theorem the_derivative_of_the_real_positive_logarithmic_quadrant_coordinates_is_injective
    (κ:ℝ)(kk:κ≠0)(z:SpaceTimeModel)(za:0<axisRead 0 z):
    Injective (fderiv ℝ (gncActualLogQuadrant κ) z):=by
  intro u v e
  have h:=e
  rw [the_positive_quadrant_sends_all_four_real_tangent_columns_into_the_same_original_signed_Gaussian_source κ kk z za u,
      the_positive_quadrant_sends_all_four_real_tangent_columns_into_the_same_original_signed_Gaussian_source κ kk z za v] at h
  have co(i:Ix4):actualWrittenABVelocity κ z u i=actualWrittenABVelocity κ z v i:=congrArg (fun w:SpaceTimeModel=>w i) h
  have coords(w:SpaceTimeModel):
      actualWrittenABVelocity κ z w 0=w 0/(κ*z 0) ∧
      actualWrittenABVelocity κ z w 1=κ/2*(z 1*w 0+z 0*w 1) ∧
      actualWrittenABVelocity κ z w 2=w 2 ∧ actualWrittenABVelocity κ z w 3=w 3:=by
    simp [actualWrittenABVelocity,eAxis,axisRead]
  have c₀:=(coords u).1.symm.trans ((co 0).trans (coords v).1)
  have c₁:=(coords u).2.1.symm.trans ((co 1).trans (coords v).2.1)
  have a0:z 0≠0:=za.ne'
  have hv:u 0=v 0:=by field_simp [kk,a0] at c₀;exact c₀
  have hv₁:u 1=v 1:=by
    rw [hv] at c₁
    have cut:κ*(z 0*(u 1-v 1))=0:=by linear_combination 2*c₁
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp cut).resolve_left kk)).resolve_left a0)
  ext i;fin_cases i
  · exact hv
  · exact hv₁
  · exact (coords u).2.2.1.symm.trans ((co 2).trans (coords v).2.2.1)
  · exact (coords u).2.2.2.symm.trans ((co 3).trans (coords v).2.2.2)

/-- The chart in the completed normal plane reads the ORIGINAL stationary
map at the actual material period s. This is not obtained from invariance
of an auxiliary, artificially extended metric. -/
theorem every_real_positive_quadrant_of_one_genuine_periodic_arm_has_its_own_physical_full_rank_map_and_its_literal_original_positive_Killing_return
    (H:ClassificationInput (M:=M) (S:=S))(X:(ℝ×(ℝ×(ℝ×ℝ)))→M)(κ P s δ:ℝ)(O:Set (ℝ×ℝ))
    (kk:κ≠0)
    (phys:∀z∈actualSingleNullCollarRead ⁻¹' (Ioo (-δ) δ×ˢ((univ:Set ℝ)×ˢO)),
      PhysicalRegularAt (X∘actualSingleNullCollarRead) z ∧
      (X∘actualSingleNullCollarRead) (z+P • eAxis 0)=H.flow.eval s ((X∘actualSingleNullCollarRead) z)):
    let K:=actualSingleNullCollarRead;let W:=K ⁻¹' (Ioo (-δ) δ×ˢ((univ:Set ℝ)×ˢO))
    let L:=(X∘K)∘gncActualLogQuadrant κ
    ∀z:SpaceTimeModel,0<z 0→gncActualLogQuadrant κ z∈W→
      PhysicalRegularAt L z ∧ L (gncActualFourQuadrantBoost (Real.exp (κ*P)) z)=H.flow.eval s (L z):=by
  intro K W L z za inside
  obtain ⟨r,per⟩:=phys _ inside
  have D:ContMDiffAt NativeSpaceTimeModel NativeSpaceTimeModel ∞ (gncActualLogQuadrant κ) z:=
    contMDiffAt_iff_contDiffAt.mpr (gnc_actual_log_quadrant_smoothAt κ z za)
  constructor
  · refine ⟨r.1.comp z D,?_⟩
    change Injective (mfderiv NativeSpaceTimeModel STModel ((X∘K)∘gncActualLogQuadrant κ) z)
    rw [mfderiv_comp z (r.1.mdifferentiableAt (by decide)) (D.mdifferentiableAt (by decide))]
    apply r.2.comp
    rw [mfderiv_eq_fderiv]
    exact the_derivative_of_the_real_positive_logarithmic_quadrant_coordinates_is_injective κ kk z za
  · change (X∘K) (gncActualLogQuadrant κ (gncActualFourQuadrantBoost _ z))=_
    rw [gnc_actual_quadrant_period_is_exact_four_coordinate_boost κ P kk z za]
    exact per

/-- Membership in the original exterior is proved on the very same
positive quadrant as the immersion. It needs neither a point in M at
A=B=0 nor an exterior extension of M across it. -/
theorem the_positive_quadrant_read_by_the_same_signed_original_exponential_stays_inside_the_original_domain_of_outer_communications
    (H:ClassificationInput (M:=M) (S:=S))(X:(ℝ×(ℝ×(ℝ×ℝ)))→M)(κ δ:ℝ)(O:Set (ℝ×ℝ))
    (kp:0<κ)(inside:∀r∈Ioo (0:ℝ) δ,∀b∈O,∀t:ℝ,X (r,t,b)∈H.outside)
    (z:SpaceTimeModel)(za:0<z 0)(zb:0<z 1)
    (hz:gncActualLogQuadrant κ z∈actualSingleNullCollarRead ⁻¹' (Ioo (-δ) δ ×ˢ ((univ:Set ℝ)×ˢO))):
    (X∘actualSingleNullCollarRead∘gncActualLogQuadrant κ) z∈H.outside:=by
  let w:=actualSingleNullCollarRead (gncActualLogQuadrant κ z)
  have pos : 0<w.1:=by
    change 0<axisRead 1 (gncActualLogQuadrant κ z)
    rw [gnc_actual_log_quadrant_true_radial_slot]
    change 0<κ*z 0*z 1/2
    exact div_pos (mul_pos (mul_pos kp za) zb) (by norm_num)
  exact inside w.1 ⟨pos,hz.1.2⟩ w.2.2 hz.2.2 w.2.1

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_positive_quadrant_read_by_the_same_signed_original_exponential_stays_inside_the_original_domain_of_outer_communications
#print axioms EMClassification.C30RSeatEnds.every_real_positive_quadrant_of_one_genuine_periodic_arm_has_its_own_physical_full_rank_map_and_its_literal_original_positive_Killing_return
