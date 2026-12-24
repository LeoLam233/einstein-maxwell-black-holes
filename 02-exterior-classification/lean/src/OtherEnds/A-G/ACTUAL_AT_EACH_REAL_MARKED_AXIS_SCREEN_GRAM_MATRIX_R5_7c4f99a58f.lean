import TOD6_OTHER_END_ACTUAL_BOTH_SPACELIKE_COLUMNS_AND_THE_LONGITUDINAL_COLUMN_OF_THE_ACTUAL_SECOND_EXPONENTIAL_AT_ZERO_HEIGHT_ARE_THE_MANIFOLD_DERIVATIVES_OF_THE_VERY_SAME_DISPLACED_FIRST_DISK_R5
import TOD6_OTHER_END_ACTUAL_THE_RAW_ORDINARY_UNIT_NULL_FLOW_AND_ITS_OWN_BOUNDED_AFFINE_PRIMITIVE_JOINTLY_PAY_ONE_GENUINE_FINITE_CHART_RADIUS_FOR_THE_COVARIANT_TIME_RATE_ON_EVERY_ENTIRE_FIRST_RADIAL_FLIGHT_R5
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 7000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]



theorem ClassificationInput.other_end_actual_at_zero_height_and_zero_spatial_displacement_the_real_physical_spatial_block_is_the_orthonormal_Gram_matrix_of_its_own_screen
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} (γ:P→ℝ→M) (L W:(q:M)→TVec q)
    (E:P→Fin 2→ℝ→SpaceTimeModel)
    (hA:H.OwnsActualAllTimeOriginalTubeAtlas γ L W E)
    (hSc:∀ y:P,let p:=γ y 0;LightScreen (H.g p) (L p) (E y 0 0) (E y 1 0)) :
    ∀ y:P,
      let Ψ:=H.originalMarkedOrbitTube (γ y) L W (E y)
      let q:OriginalGeneratorTubeParameters:=(0,(0,0))
      let T:=mfderiv 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel Ψ q
      let X:=T (0,((1,0),0))
      let Y:=T (0,((0,1),0))
      H.g (Ψ q) X X=1 ∧ H.g (Ψ q) Y Y=1 ∧ H.g (Ψ q) X Y=0 := by
  obtain ⟨I,δ,_,_,hδ,_,_,hAt⟩:=hA
  intro y
  let Ψ:=H.originalMarkedOrbitTube (γ y) L W (E y)
  let q:OriginalGeneratorTubeParameters:=(0,(0,0))
  let T:=mfderiv 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel Ψ q
  let j:=γ y 0
  let X:=E y 0 0
  let Y:=E y 1 0
  let D:=genuineScreenDiskLaunch X Y
  have h0:‖(0:ℝ×(ℝ×ℝ))‖<δ:=by simpa only [norm_zero] using hδ
  obtain ⟨i,_,hS,_⟩:=hAt 0 h0 y 0
  have hM:MDifferentiableAt 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel Ψ q:=(H.other_end_actual_written_metric_of_any_two_tube_columns_is_the_intrinsic_same_spacetime_metric_on_the_genuine_manifold_derivatives
    (γ i 0) Ψ q 0 0 hS.1 (hS.2.differentiableAt (by norm_num))).1
  obtain ⟨hb,hSp,_⟩:=H.other_end_actual_on_the_whole_zero_height_screen_the_true_two_stage_map_owns_exactly_the_spatial_and_temporal_columns_of_its_own_first_disk
    (γ y) L W (E y) 0 0 hM
  obtain ⟨hb',_,hD⟩:=H.other_end_actual_linear_original_screen_exponential_at_zero_has_its_full_untwisted_physical_mfderivative j D
  have hp:Ψ q=j:=hb.trans hb'
  have h₁:(show SpaceTimeModel from T (0,((1,0),0)))=X:=by
    refine (hSp (1,0)).trans ((hD (1,0)).trans ?_)
    change (1:ℝ) • X+(0:ℝ) • Y=X
    simp
  have h₂:(show SpaceTimeModel from T (0,((0,1),0)))=Y:=by
    refine (hSp (0,1)).trans ((hD (0,1)).trans ?_)
    change (0:ℝ) • X+(1:ℝ) • Y=Y
    simp
  change H.g (Ψ q) (T (0,((1,0),0))) (T (0,((1,0),0)))=1 ∧ H.g (Ψ q) (T (0,((0,1),0))) (T (0,((0,1),0)))=1 ∧ H.g (Ψ q) (T (0,((1,0),0))) (T (0,((0,1),0)))=0
  rw [hp]
  let Q:=fun u v:SpaceTimeModel=>H.g j u v
  exact ⟨(congrArg₂ Q h₁ h₁).trans (hSc y).XX,(congrArg₂ Q h₂ h₂).trans (hSc y).YY,(congrArg₂ Q h₁ h₂).trans (hSc y).XY⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_at_zero_height_and_zero_spatial_displacement_the_real_physical_spatial_block_is_the_orthonormal_Gram_matrix_of_its_own_screen
