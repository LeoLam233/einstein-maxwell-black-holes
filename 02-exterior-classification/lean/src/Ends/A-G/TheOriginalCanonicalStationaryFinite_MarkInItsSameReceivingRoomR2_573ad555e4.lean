import C30RSeatEndsTheSameCommonSignedFiniteFaceReflectionOfTheOriginalParameterFamilyPaysEverySpacetimeWordOfItsErrorToArbitraryOrderUniformlyAllTheWayToTheOriginalAxisR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic
open TopologicalSpace Metric Tod3.ChartCovariance Tod3.StationaryTransform Tod3.StationaryRicci
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]


theorem the_actual_canonical_family_of_the_same_finite_horizon_spacetime_writer_has_a_uniformly_smooth_opposite_quadrant_extension_whose_every_spacetime_word_agrees_to_arbitrary_order_across_its_physical_zero_section
 (H:ClassificationInput (M:=M) (S:=S))(Qe:ActualNormalizedErnstPotentials H)
 (X:E→M)(T a:ℝ)(gt:1<a)(O:Opens E)
 (regular:∀z∈O,0<z 0→0<z 1→ContMDiffAt STModel STModel ∞ X z ∧ X z∈H.outside)
 (ret:∀z∈O,0<z 0→0<z 1→X (gncActualFourQuadrantBoost a z)=H.flow.eval T (X z))
 (g:ℝ→Cov2)
 (physical:∀s∈Icc (0:ℝ) 1,∀x∈O,0<x 0→0<x 1→g s x=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s) x)
 (sm:∀s∈Icc (0:ℝ) 1,∀z∈O,∀i j,ContDiffAt ℝ ∞ (fun w:ℝ×E=>g w.1 w.2 i j) (s,z))
 (p:E)(pO:p∈O)(p0:p 0=0)(p1:p 1=0):
 ∃U:Opens E,p∈U ∧ (U:Set E)⊆O ∧ MapsTo actualFaceReflectLinear U U ∧
 (∀s∈Icc (0:ℝ) 1,let B:=actualFaceNullBlendedMetric (g s)
 (∀i j,ContDiffOn ℝ ∞ (fun z=>B z i j) U) ∧ actualGraphFaceMetricPull B=B ∧
 (∀z∈U,0≤z 0→0≤z 1→B z=g s z) ∧
 (∀z∈U,0<z 0→0<z 1→B z=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s) z)) ∧
 ∀p':E,p'∈U→actualGraphNormalRadius p'=0→∃r>0,closedBall p' r⊆U ∧
 ∀(n:ℕ)(I:List Ix4)(i j:Ix4),∃L≥0,∀s∈Icc (0:ℝ) 1,∀z∈closedBall p' r,
 |actualFaceAxisWord actualFaceAmbientAxis I (fun w=>actualFaceNullBlendedMetric (g s) w i j-g s w i j) z|≤L*(actualGraphNormalRadius z)^n:=by
 classical
 obtain ⟨U,up,sub,rev,e⟩:=one_and_the_same_original_signed_room_reflects_every_member_of_the_actual_stationary_canonical_family_and_reads_its_unchanged_true_spacetime_tensor_on_the_entire_positive_wedge H Qe X T a gt O regular ret g physical sm p pO p0 p1
 refine ⟨U,up,sub,rev,e,?_⟩
 intro y hy zero
 exact a_fixed_real_signed_receiving_room_of_the_canonical_family_controls_every_spacetime_derivative_of_its_reflection_error_to_any_order_uniformly_in_the_real_deformation_parameter
   (Icc (0:ℝ) 1) isCompact_Icc U g (fun s hs z hz=>sm s hs z (sub hz)) rev
   (fun s hs=>(e s hs).1) (fun s hs=>(e s hs).2.2.1) y hy zero
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_canonical_family_of_the_same_finite_horizon_spacetime_writer_has_a_uniformly_smooth_opposite_quadrant_extension_whose_every_spacetime_word_agrees_to_arbitrary_order_across_its_physical_zero_section
