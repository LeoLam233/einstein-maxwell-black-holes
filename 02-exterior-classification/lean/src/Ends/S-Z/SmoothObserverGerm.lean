import C30RSeatEndsAffineUniqueness
import TOD6_OTHER_END_ACTUAL_C30R_ONE_TRUE_OBSERVER_ON_THE_WHOLE_COMPACT_MIXED_EDGE_PAYS_THE_ORDINARY_GERM_OF_THE_PHYSICAL_STATIONARY_AFFINE_TRANSITION_R4
import TOD6_OTHER_END_ACTUAL_C30R_THE_ACTUAL_SMOOTH_OBSERVER_NORMALIZATION_OF_AN_ORDINARY_NATIVE_RAY_IS_A_POSITIVE_MULTIPLE_OF_EVERY_ORIENTED_INTRINSIC_MARK_ON_BOTH_TIME_ORIENTATIONS
import TOD6_OTHER_END_ACTUAL_C30R_EVERY_POINT_OF_ONE_OPEN_TRUE_ORDINARY_NATIVE_NULL_SHEET_HAS_AN_ACTUAL_ORIENTED_OR_REVERSED_GENERATOR_GERM_OF_THE_SAME_PHYSICAL_CLOCK_R3
import TOD6_OTHER_END_ACTUAL_THE_JOINT_NATIVE_MOTION_OF_ORIGINAL_ORDINARY_HORIZON_GENERATOR_LABELS_OBEYS_THE_TRUE_LOCAL_KILLING_GROUP_LAW_SIMULTANEOUSLY_IN_BOTH_TIME_PARAMETERS_AND_IN_THE_LABEL_WITHOUT_AN_INVARIANT_SECTION
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- A SINGLE actual smooth observer over the whole compact physical cut pays a
smooth affine time and speed for the observer-normalized global intrinsic mark.
The registration k can be independently chosen and need have no regularity.
There is no independent choice of the receiving physical point or velocity. -/
theorem one_global_physical_observer_gives_the_true_smooth_stationary_affine_germ_for_every_intrinsic_mark_in_every_native_ordinary_chart
    (H:ClassificationInput (M:=M) (S:=S))(C:Set M)(compact:IsCompact C):
    ∃W:(x:M)→TVec x,(∀x∈C,FutureTimelike H.g H.timeDirection x (W x)) ∧
      (∀m:M,∀z∈(extChartAt STModel m).target,ContDiffAt ℝ ∞ (writtenTime W m) z) ∧
      ∀p∈C,p∈H.Hplus→∀(A:OriginalNormalizedSmoothNullLeafRoom H p)(f:(ℝ×ℝ)→ℝ),f 0=0→ContDiffAt ℝ ∞ f 0→
      let J:=A.actualTimeAngleSweep;let q:=fun y:ℝ×ℝ=>J (f y,y)
      let P:=fun a:OriginalOneSheetWidePlane=>(A.read (H.flow.eval a.1 (J (0,a.2)))).2.1
      ∀k:(ℝ×ℝ)→SpaceTimeModel,
      (∀ᶠ y in 𝓝 (0:ℝ×ℝ),q y∈C ∧ q y∈H.Hplus ∧ H.trueOrientedOrdinaryHorizonVelocity (q y) (k y))→
      let Z:=fun y:ℝ×ℝ=>(q y,horizonObserverNormalize (H.g (q y)) (k y) (W (q y)))
      ∃b:OriginalOneSheetWidePlane→ℝ×ℝ,ContDiffAt ℝ ∞ b 0 ∧
        ∀ᶠ a in 𝓝 (0:OriginalOneSheetWidePlane),ActualAffineRead H (H.stationaryPhase a.1 (Z a.2)) (Z (P a)) (b a) :=by
  obtain ⟨W,wt,reg,all⟩:=H.the_actual_smooth_observer_on_the_entire_compact_physical_edge_supplies_the_genuine_smooth_affine_stationary_recut_in_every_ordinary_chart_even_if_the_other_labels_are_bifurcating C compact
  refine ⟨W,wt,reg,?_⟩
  intro p pin ordinary A f zero smooth J q P k initials Z
  let E:=OriginalOneSheetWidePlane
  let f0:=fun y:ℝ×ℝ=>(f y,y)
  let vel:=fun a:E=>velocity (fun t:ℝ=>J (t,a.2)) a.1
  let K:=fun y:ℝ×ℝ=>(q y,horizonObserverNormalize (H.g (q y)) (vel (f0 y)) (W (q y)))
  obtain ⟨τ,d,ts,ds,physical⟩:=all p pin ordinary A f zero smooth
  have ft:Tendsto f0 (𝓝 (0:ℝ×ℝ)) (𝓝 (0:E)):= (show Tendsto f (𝓝 (0:ℝ×ℝ)) (𝓝 0) from zero ▸ smooth.continuousAt.tendsto).prodMk_nhds tendsto_id
  have rd:=A.at_every_point_of_the_same_true_ordinary_open_native_sheet_its_actual_clock_velocity_supplies_the_oriented_horizon_mark_in_one_of_the_two_physical_directions
  have eq:∀ᶠ y in 𝓝 (0:ℝ×ℝ),K y=Z y:=by
    filter_upwards [initials,ft.eventually rd] with y gr axis
    exact Prod.ext rfl (H.normalizing_either_native_clock_direction_of_a_genuine_ordinary_ray_by_any_future_observer_gives_a_positive_multiple_of_every_intrinsic_future_mark_and_the_same_original_affine_relation (q y) gr.2.1 (k y) (vel (f0 y)) (W (q y)) gr.2.2 axis (wt _ gr.1)).2.2.1
  obtain ⟨pc,id,_,_⟩:=A.the_jointly_smooth_native_ordinary_screen_motion_satisfies_the_original_Killing_group_law_as_a_single_germ_in_two_times_and_the_angle_even_though_its_section_may_move
  have p0:P (0:E)=0:=id.self_of_nhds
  have pt:Tendsto P (𝓝 (0:E)) (𝓝 (0:ℝ×ℝ)):=p0 ▸ pc.self_of_nhds.continuousAt.tendsto
  have snd:Tendsto (Prod.snd:E→ℝ×ℝ) (𝓝 (0:E)) (𝓝 (0:ℝ×ℝ)):=continuous_snd.tendsto 0
  refine ⟨fun a=>(τ a,d a),ts.prodMk ds,?_⟩
  filter_upwards [physical,snd.eventually eq,pt.eventually eq] with a pay src dst
  rw [←src,←dst]
  exact ⟨pay.2.1,pay.1,pay.2.2⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.one_global_physical_observer_gives_the_true_smooth_stationary_affine_germ_for_every_intrinsic_mark_in_every_native_ordinary_chart
