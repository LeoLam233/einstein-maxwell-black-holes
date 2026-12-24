import TOD6_OTHER_END_ACTUAL_ONE_ACTUAL_HORIZON_ROOM_READS_THE_PHYSICAL_ENDPOINT_ITS_OWN_GRAPH_TANGENT_SPACE_AND_ITS_RADIAL_NULL_NORMAL_ON_A_FULL_GERM_OF_NATIVE_SCREEN_DISKS_R4
import TOD6_OTHER_END_ACTUAL_THE_SPATIAL_DERIVATIVES_OF_A_GENUINE_FIRST_DISK_WITH_VALUES_ON_ONE_ORIGINAL_GRAPH_PAIR_TO_ZERO_WITH_ITS_ACTUAL_TRANSPORTED_NULL_GENERATOR_R2
import TOD6_OTHER_END_ACTUAL_AN_EXACT_WRITTEN_FIRST_DERIVATIVE_AND_THE_ACTUAL_TARGET_GERM_DETERMINE_THE_PHYSICAL_MANIFOLD_DERIVATIVE_WITHOUT_AN_EXTRA_SMOOTHNESS_PREMISE_R2
open Set Filter Function MeasureTheory Metric
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4600
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
attribute [local instance] actualPathCoverTopology
/-- All four inputs of the calculation live at the same actual
exponential endpoint; the differential is the manifold differential with
respect to the physical launch coordinate, not an affine placeholder. -/
theorem ClassificationInput.other_end_actual_the_physical_mfderivative_of_the_true_first_disk_is_orthogonal_to_its_own_radially_transported_generator
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) {V:Set M} (D:H.ActualHorizonGraphBox p V)
    {Q:Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] (b:M) (B:Q→TVec b) (k:TVec b) (w:Q)
    (hPay:∀ᶠ u:Q in 𝓝 w,D.PaysPhysicalEndpointTangent b (B u) k)
    (hF:MDifferentiableAt 𝓘(ℝ,Q) STModel (fun u:Q => H.actualExpBase (b,B u)) w) :
    let F:=fun u:Q => H.actualExpBase (b,B u)
    let K:=(H.generatorActualTransportEnd ((b,B w),k)).2
    ∀ d:Q,H.g (F w) K (mfderiv 𝓘(ℝ,Q) STModel F w d)=0 := by
  dsimp only
  let F:=fun u:Q => H.actualExpBase (b,B u)
  let K:=(H.generatorActualTransportEnd ((b,B w),k)).2
  let e:=extChartAt STModel p
  let o:=e p
  let X:=fun y:SpaceModel => fluxBoxFrame 1 (by norm_num) (D.b y,y)
  let G:=nullFluxBoxMetric (coordTensor H.g p) o D.L
  let m:=chartGradient G (horizonActualGraphDefining D.b)
  let J:=fun u:Q => D.L.symm (e (F u)-o)
  let P₀:=nullAreaGraphProjection
  have h₀:=hPay.self_of_nhds
  obtain ⟨hp,_,hX,hK,hRad⟩:=h₀
  have he : MDifferentiableAt STModel STModel e (F w) := mdifferentiableAt_extChartAt
    (I:=STModel) (x:=p) (by simpa only [e,extChartAt_source] using hp)
  have hE : DifferentiableAt ℝ (e ∘ F) w := mdifferentiableAt_iff_differentiableAt.mp (he.comp w hF)
  have hJ : HasFDerivAt J (D.L.symm.toContinuousLinearMap.comp (fderiv ℝ (e ∘ F) w)) w :=
    D.L.symm.toContinuousLinearMap.hasFDerivAt.comp w (hE.hasFDerivAt.sub_const o)
  have hGraph : ∀ᶠ u:Q in 𝓝 w,J u=X (P₀ (J u)) := hPay.mono (fun _ h => h.2.1)
  have hTest:=other_end_actual_derivative_of_a_disk_germ_contained_in_the_true_graph_annihilates_the_parallel_radical
    G X P₀ J w (m (J w)) (D.L.symm (chartForward p (F w) K)) hJ.differentiableAt
    (hX.differentiableAt (by norm_num)) hGraph hRad hK
  intro d
  have heq : fderiv ℝ (e ∘ F) w d=chartForward p (F w) (mfderiv 𝓘(ℝ,Q) STModel F w d) := by
    rw [←mfderiv_eq_fderiv,mfderiv_comp w he hF]
    rfl
  have hEq : fderiv ℝ J w d=D.L.symm (chartForward p (F w) (mfderiv 𝓘(ℝ,Q) STModel F w d)) := by
    rw [hJ.fderiv]
    exact congrArg D.L.symm heq
  have hu:=hTest d
  rw [hEq] at hu
  have hRead:=H.other_end_actual_original_physical_scalar_pairing_of_two_native_vectors_equals_the_normalized_affine_reading
    p (F w) hp o D.L K (mfderiv 𝓘(ℝ,Q) STModel F w d)
  exact hRead.trans hu

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_the_physical_mfderivative_of_the_true_first_disk_is_orthogonal_to_its_own_radially_transported_generator
