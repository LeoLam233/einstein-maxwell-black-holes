import C30RSeatEndsTheTwoActualPositiveNormalRatiosAtAnUntouchedPhysicalEndHaveExactlyTheirTrueTranslatedCanonicalFourTensorThroughoutTheSameSpacetimeGerm
import C30RSeatEndsTheRegularFourDimensionalMaterialWriterOfAnUntouchedOriginalEndDeterminesItsActualSmoothInvertibleClockAndOrbitCoordinateChangeInsideAnyNativeOldRoomOnItsWholeGermR4
import C30RSeatEndsTheFourGenuineWritersOfANondegenerateOriginalMaterialMetricHaveIndependentPhysicalColumnsInThatActualSpacetimeAtTheUncutPointR3

namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Matrix Tod4 ClassificationInput Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]{H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => (C30RBase H)

/-- In either real Gaussian arm, the negative determinant already paid
by the two power barriers yields a genuine local clock and spatial
chart of full rank. Both tensor identities are neighbourhood identities. -/
theorem the_negative_determinant_and_two_positive_physical_normal_axes_of_the_uncut_window_produce_its_actual_invertible_time_and_orbit_chart_and_the_exact_four_tensor_in_every_genuine_old_room
 (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (X₀:E→M)(μ ν κ ε T:ℝ)(c z:E)(s₀:ℝ)(t:E→ℝ)(q:E→Q)(p:Q):
 letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
 let ψ:=actualTwoRatioRindlerShape μ ν κ
 let f:=fun w:E=>c+ε • ψ w
 let X:=(H.flow.eval T)∘(X₀∘f)
 let e:=extChartAt CutModel p
 let F:=fun w:E=>actualAxisRepack.symm (t w,e (q w))
 (∀ᶠ w in 𝓝 z,PhysicalRegularAt X₀ (f w) ∧ X₀ (f w)∈H.outside)→
 (actualRindlerShrunkFourTensor X₀ Qe s₀ ε c ψ z).det<0→
 X=ᶠ[𝓝 z](fun w:E=>(N.product (t w,q w)).val)→q z∈e.source→
 PhysicalRegularAt X z ∧ ContDiffAt ℝ ∞ F z ∧ IsUnit (actualChartJacobian F z).det ∧
 (∀w:E,actualAxisRepack (F w)=(t w,e (q w))) ∧ X=ᶠ[𝓝 z](c30rSourceRoom N p)∘F ∧
 (∀s:ℝ,(fun w:E=>(actualChartJacobian F w).transpose*c30rGSharpFromOriginal N Qe p s (F w)*actualChartJacobian F w)
      =ᶠ[𝓝 z]restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s)) ∧
 ∀s:ℝ,(fun w:E=>(ε⁻¹^2) • restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s) w)
      =ᶠ[𝓝 z]actualRindlerShrunkFourTensor X₀ Qe s ε c ψ:=by
 letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
 intro ψ f X e F room det same mem
 obtain ⟨sm,P⟩:=the_actual_positive_ratio_material_writer_has_its_original_all_time_scaled_Ernst_tensor_on_the_whole_untouched_positive_spacetime_germ
   Qe X₀ μ ν κ ε T c z room
 have atz:(ε⁻¹^2) • restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s₀) z=
    actualRindlerShrunkFourTensor X₀ Qe s₀ ε c ψ z:=(P s₀).self_of_nhds
 have non:(restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s₀) z).det≠0:=by
   intro h
   apply (ne_of_lt det)
   rw [←atz,Matrix.det_smul,h,mul_zero]
 have reg:PhysicalRegularAt X z:=⟨sm,the_nondegenerate_value_of_the_actual_written_four_tensor_makes_the_same_original_material_map_injective_on_its_own_native_tangent_columns X (c30rGlobalSharpTensor Qe s₀) z non⟩
 obtain ⟨C,U,S,V,Z⟩:=the_actual_original_regular_end_writer_in_a_retained_region_produces_its_own_smooth_invertible_physical_time_and_orbit_frame_and_the_same_full_raw_metric_germ N Qe X t q p z reg same mem
 exact ⟨reg,C,U,S,V,Z,P⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_negative_determinant_and_two_positive_physical_normal_axes_of_the_uncut_window_produce_its_actual_invertible_time_and_orbit_chart_and_the_exact_four_tensor_in_every_genuine_old_room
