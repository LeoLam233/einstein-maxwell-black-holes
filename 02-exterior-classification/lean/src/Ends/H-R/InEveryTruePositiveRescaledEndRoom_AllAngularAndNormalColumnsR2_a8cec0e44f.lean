import C30RSeatEndsAnyActualSignedTwoAxisMaterialReadingOfTheOriginalStationaryMetricFieldAndGeneratorExtendsAllThreeLiteralErnstPotentialsAcrossItsPossiblyMissingCornerWithoutBoundaryTracesR3
import TOD2_FORWARD_KN_ACTUAL_THE_CORRECTED_COMPLEX_KILLING_FIELD_IN_EVERY_HODGE_POSITIVE_SOURCE_BOX_IS_THE_PULLBACK_OF_ONE_PAIR_OF_GENUINE_ORIGINAL_SPACETIME_TENSORS_INCLUDING_THEIR_TWIST_M91
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Tod3.Recovery Tod4 Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology ContDiff Matrix BigOperators Manifold
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The two complex components below are the actual (unrotated) corrected
Killing tensor of the input end, not its contraction with a chosen normal.
Every input can be read on a true positive open set; a corner point outside
the spacetime is never used to determine the Hodge orientation. -/
theorem the_same_genuine_material_room_reads_both_components_of_the_original_Maxwell_corrected_Komar_tensor_on_every_pair_using_one_physical_Hodge_sign
 (H:ClassificationInput (M:=M) (S:=S))(o:ActualOrientationOn H.outside)(a b:M→ℝ)
 (X:E→M)(U:Set E)(uo:IsOpen U)(conn:IsPreconnected U)(p:E)(hp:p∈U)(js:ContMDiffOn STModel STModel ∞ X U)
 (live:MapsTo X U H.outside)(V:E→E)(smooth:ContDiffOn ℝ ∞ V U)
 (velocity:∀x∈U,mfderiv STModel STModel X x (V x)=H.T (X x))
 (det:∀x∈U,(restMassActualNativeSpacetimeTensorPull X H.g x).det<0):
 let G:=restMassActualNativeSpacetimeTensorPull X H.g
 let F:=restMassActualNativeSpacetimeTensorPull X H.F
 let K:=writtenKillingTwo G V
 ∃σ:ℝ,(σ=1 ∨ σ= -1) ∧ EqOn K (restMassActualNativeSpacetimeTensorPull X (actualExteriorOne (fun p=>H.g p (H.T p)))) U ∧
   EqOn (writtenFixedHodge G F σ) (restMassActualNativeSpacetimeTensorPull X (actualOrientedDual o H.g H.F)) U ∧
   EqOn (writtenFixedHodge G K σ) (restMassActualNativeSpacetimeTensorPull X (actualOrientedDual o H.g (actualExteriorOne (fun p=>H.g p (H.T p))))) U ∧
   EqOn (fun x=>K x-(2:ℝ) • ((a (X x)) • F x+(b (X x)) • writtenFixedHodge G F σ x))
         (restMassActualNativeSpacetimeTensorPull X (knActualPhysicalCorrectedRealTwo H o a b)) U ∧
   EqOn (fun x=>writtenFixedHodge G K σ x-(2:ℝ) • ((a (X x)) • writtenFixedHodge G F σ x-(b (X x)) • F x))
         (restMassActualNativeSpacetimeTensorPull X (actualCorrectedTwistTwo H o a b)) U:=by
 intro G F K
 have kg:EqOn K (restMassActualNativeSpacetimeTensorPull X (actualExteriorOne (fun p=>H.g p (H.T p)))) U:=
   the_genuine_original_Komar_form_on_a_signed_or_completed_end_is_the_actual_exterior_derivative_of_its_own_written_stationary_covector_on_every_true_positive_point H X U uo js G V
     (rest_mass_actual_native_spacetime_tensor_smooth_of_actual_tensor X H.g H.g_smooth U uo js) smooth (fun _ _=>rfl) velocity
 obtain ⟨σ,su,hand⟩:=every_true_connected_positive_spacetime_material_writer_has_a_single_original_Hodge_orientation_without_postulating_a_virtual_spacetime_corner
   o H.g X U uo conn p hp live js (fun x hx=>(det x hx).ne)
 have dual(B:MetricField M)(Z:Cov2)(read:EqOn Z (restMassActualNativeSpacetimeTensorPull X B) U):
    EqOn (writtenFixedHodge G Z σ) (restMassActualNativeSpacetimeTensorPull X (actualOrientedDual o H.g B)) U:=by
   intro x hx
   have jx:=js.contMDiffAt (uo.mem_nhds hx)
   apply the_same_real_orientation_pulls_the_original_Hodge_star_to_a_fixed_smooth_signed_matrix_everywhere_on_the_actual_positive_part H o X x jx (live hx) B G Z rfl (read hx) (det x hx) σ su
   rw [the_actual_material_frame_matrix_is_the_jacobian_of_the_same_old_receiving_chart X _ x jx (mem_extChartAt_source _)]
   exact hand x hx _ (mem_extChartAt_source _)
 have dF:=dual H.F F (fun _ _=>rfl)
 have dK:=dual _ K kg
 refine ⟨σ,su,kg,dF,dK,?_,?_⟩
 · intro x hx;dsimp only;rw [kg hx,dF hx]
   ext i j
   rfl
 · intro x hx;dsimp only;rw [dK hx,dF hx]
   ext i j
   rfl
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_genuine_material_room_reads_both_components_of_the_original_Maxwell_corrected_Komar_tensor_on_every_pair_using_one_physical_Hodge_sign
