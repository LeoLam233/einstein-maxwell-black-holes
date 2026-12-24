import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_MANIFOLD_SPATIAL_DERIVATIVE_OF_EACH_GENUINE_FIRST_SCREEN_DISK_ANNIHILATES_ITS_OWN_PARALLEL_NULL_GENERATOR_IN_THE_ORIGINAL_SPACETIME_R5
import TOD6_OTHER_END_ACTUAL_THE_GENUINE_LINEAR_FIRST_DISKS_OF_ANY_CONTINUOUSLY_MARKED_PHYSICAL_SCREEN_PAIR_ARE_MANIFOLD_DIFFERENTIABLE_IN_THE_SPATIAL_LAUNCH_VARIABLE_ON_A_COMMON_RADIUS_R2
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
  [MeasurableSpace M] [BorelSpace M]
attribute [local instance] actualPathCoverTopology
theorem ClassificationInput.other_end_actual_original_compact_first_screens_pair_to_zero_with_their_own_physical_radial_K_on_a_common_disk
    (H:ClassificationInput (M:=M) (S:=S))
    {P:Type*} [TopologicalSpace P] [CompactSpace P]
    (b:P→M) (hb:Continuous b) (k U W:(y:P)→TVec (b y))
    (hH:∀ y, b y∈H.HplusClosed ∧ b y∈chronoFuture H.g H.timeDirection H.saturatedEnd)
    (hSlots:∀ y, H.g (b y) (k y) (k y)=0 ∧ H.g (b y) (k y) (H.timeDirection (b y))≠0 ∧
      H.g (b y) (k y) (U y)=0 ∧ H.g (b y) (k y) (W y)=0)
    (hRead:∀ y, ContinuousAt (fun t => chartForward (b y) (b t) (U t)) y ∧
      ContinuousAt (fun t => chartForward (b y) (b t) (W t)) y)
    (γ:P→ℝ→M) (hγ:∀ y, γ y 0=b y ∧ ContinuousAt (γ y) 0 ∧
      (∀ᶠ s in 𝓝 (0:ℝ), γ y s∈H.HplusClosed) ∧
      ∀ p:M, b y∈(extChartAt STModel p).source →
        HasDerivAt (fun s => (extChartAt STModel p) (γ y s)) (chartForward p (b y) (k y)) 0)
    :
    let F:=fun (a:ℝ×ℝ) (y:P) => H.actualExpBase (b y,a.1 • U y+a.2 • W y)
    let K:=fun (a:ℝ×ℝ) (y:P) => (H.generatorActualTransportEnd ((b y,a.1 • U y+a.2 • W y),k y)).2
    ∃ ε>0,∀ a:ℝ×ℝ,‖a‖<ε → ∀ y:P,MDifferentiableAt 𝓘(ℝ,ℝ×ℝ) STModel (fun w => F w y) a ∧
      ∀ d:ℝ×ℝ,H.g (F a y) (K a y) (mfderiv 𝓘(ℝ,ℝ×ℝ) STModel (fun w => F w y) a d)=0 := by
  dsimp only
  let F:=fun (a:ℝ×ℝ) (y:P) => H.actualExpBase (b y,a.1 • U y+a.2 • W y)
  let K:=fun (a:ℝ×ℝ) (y:P) => (H.generatorActualTransportEnd ((b y,a.1 • U y+a.2 • W y),k y)).2
  let T:Set ((ℝ×ℝ)×P):={z|MDifferentiableAt 𝓘(ℝ,ℝ×ℝ) STModel (fun w => F w z.2) z.1 ∧
    ∀ d:ℝ×ℝ,H.g (F z.1 z.2) (K z.1 z.2) (mfderiv 𝓘(ℝ,ℝ×ℝ) STModel (fun w => F w z.2) z.1 d)=0}
  have hInt (x:P) : ((0:ℝ×ℝ),x)∈interior T := by
    obtain ⟨V,_,_,D,_,hPay⟩:=H.other_end_actual_same_original_horizon_room_records_all_true_screen_endpoint_tangent_spaces_and_physical_line_readings
      b hb k U W hH hSlots hRead γ hγ x
    obtain ⟨N,hN,hNo,hNx⟩:=_root_.mem_nhds_iff.mp hPay
    have hDiff:=H.other_end_actual_native_first_screen_disk_differentiability_is_a_full_product_germ_over_every_continuous_marked_screen_pair
      b hb U W x (hRead x).1 (hRead x).2
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hNo.mem_nhds hNx,hDiff] with z hz hd
    let B:=fun a:ℝ×ℝ => a.1 • U z.2+a.2 • W z.2
    have hinc : Continuous (fun w:ℝ×ℝ => (w,z.2)) := continuous_id.prodMk continuous_const
    have hLoc : ∀ᶠ u:ℝ×ℝ in 𝓝 z.1,D.PaysPhysicalEndpointTangent (b z.2) (B u) (k z.2) := by
      filter_upwards [(hNo.preimage hinc).mem_nhds (show (z.1,z.2)∈N from hz)] with u hu
      exact hN hu
    exact ⟨hd,H.other_end_actual_the_physical_mfderivative_of_the_true_first_disk_is_orthogonal_to_its_own_radially_transported_generator
      (b x) D (b z.2) B (k z.2) z.1 hLoc hd⟩
  obtain ⟨ε,hε,hh⟩:=horizon_generator_compact_frame_common_open_radius (interior T) isOpen_interior hInt
  have hInc : interior T⊆T := interior_subset
  exact ⟨ε,hε,fun a ha y => hInc (hh a ha y)⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_original_compact_first_screens_pair_to_zero_with_their_own_physical_radial_K_on_a_common_disk
