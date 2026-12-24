import TOD6_OTHER_END_ACTUAL_THE_TRUE_ORDINARY_HORIZON_OWNS_A_LOCAL_AMBIENT_MANIFOLD_CHART_WHOSE_FULL_ZERO_STRATUM_IS_THE_ACTUAL_NATIVE_NULL_FOLIATION_AND_ALL_ITS_TIME_LINES_HAVE_NONZERO_PHYSICAL_NULL_VELOCITY_R5
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

structure OriginalActualOrdinaryNullLeafRoom (H:ClassificationInput (M:=M) (S:=S)) (p:M) where
  toPhysical : OriginalGeneratorTubeParameters→M
  read : M→OriginalGeneratorTubeParameters
  to_zero : toPhysical 0=p
  read_center : read p=0
  to_regular : ContMDiffAt 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel (1+1) toPhysical 0
  read_regular : ContMDiffAt STModel 𝓘(ℝ,OriginalGeneratorTubeParameters) (1+1) read p
  domain : Set M
  open_domain : IsOpen domain
  center_mem : p∈domain
  angular_constant : ∀a b:ℝ,a≤b→∀c:ℝ→M,ContinuousOn c (Icc a b)→MapsTo c (Icc a b) domain→MapsTo c (Icc a b) H.HplusClosed→
    (∀t∈Ioo a b,MDifferentiableAt RModel STModel c t ∧ H.g (c t) (velocity c t) (velocity c t)=0)→(read (c b)).2.1=(read (c a)).2.1
  event_inverse : ∀ᶠ x:M in 𝓝 p,toPhysical (read x)=x
  native_face : ∀ᶠ q:OriginalGeneratorTubeParameters in 𝓝 0,read (toPhysical q)=q ∧ (toPhysical q∈H.HplusClosed ↔ q.2.2=0) ∧
    (q.2.2=0 → let c:=fun t:ℝ=>toPhysical (t,q.2)
      MDifferentiableAt RModel STModel c q.1 ∧ velocity c q.1≠0 ∧ H.g (toPhysical q) (velocity c q.1) (velocity c q.1)=0)

theorem ClassificationInput.the_original_inputs_supply_a_true_local_angular_generator_room_with_its_own_actual_null_foliation_and_the_same_intrinsic_screen_on_all_overlapping_null_arcs
    (H:ClassificationInput (M:=M) (S:=S)) (p:M)(hp:p∈H.Hplus):Nonempty (OriginalActualOrdinaryNullLeafRoom H p):=by
  obtain ⟨Φ,ρ,zero,center,_,_,toReg,readReg,⟨O,op,mem,hO⟩,inv,jets⟩:=
    H.the_original_ordinary_horizon_owns_a_genuine_spacetime_coordinate_germ_with_exact_inverse_zero_face_and_nonzero_intrinsic_null_time_lines p hp
  exact ⟨⟨Φ,ρ,zero,center,toReg,readReg,O,op,mem,hO,inv,jets⟩⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_original_inputs_supply_a_true_local_angular_generator_room_with_its_own_actual_null_foliation_and_the_same_intrinsic_screen_on_all_overlapping_null_arcs
