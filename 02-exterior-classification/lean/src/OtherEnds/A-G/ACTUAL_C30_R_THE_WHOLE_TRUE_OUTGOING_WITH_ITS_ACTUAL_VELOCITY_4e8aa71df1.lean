import TOD6_OTHER_END_ACTUAL_C30R_EACH_ACTUAL_SEPARATED_CORNER_FOOT_FLOW_HAS_ONE_SMOOTH_NONAFFINITY_ON_A_FULL_ROOM_AND_SATISFIES_ITS_ORIGINAL_PHYSICAL_PREGEODESIC_EQUATION_ON_THE_WHOLE_CLOSED_OUTGOING_HALF_INCLUDING_THE_COMMON_LIP_R4
import TOD6_OTHER_END_ACTUAL_C30R_EVERY_GENUINE_NATIVE_BIFURCATION_RAY_WITH_ITS_OWN_CLOSED_HALF_NONAFFINITY_HAS_THE_ENTIRE_PHYSICAL_CLOCK_IN_ONE_MAXIMAL_AFFINE_GENERATOR_AND_A_POSITIVE_PHYSICAL_VELOCITY_FACTOR_R2
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

open ClassificationInput
attribute [local instance] actualPathCoverTopology
namespace ClassificationInput.OriginalOneSideCornerJetBox.ActualPhysicalFootChart
theorem the_actual_closed_corner_foot_flow_has_one_uniform_angular_disk_and_one_outgoing_native_width_filled_by_the_true_maximal_affine_generators_with_their_own_angular_origins
    [MeasurableSpace M][BorelSpace M]{H:ClassificationInput (M:=M) (S:=S)}{p:M}{D:H.OriginalOneSideCornerJetBox p}{b:Bool}{U:Set M}(A:D.ActualPhysicalFootChart b U):
    let V:=OriginalCornerTransversePlane D.axis;let E:=V×ℝ;let j: E→SpaceTimeModel:=extChartAt STModel p ∘ A.flow;let W:E:=(0,1)
    ∃d>0,∀y:V,‖y‖<d→let v:=fun t:ℝ=>fderiv ℝ j (y,t) W
      let z:=phaseOut p (j (y,0),v 0)
      ∃Φ:ℝ→ℝ,Φ 0=0 ∧ StrictMono Φ ∧ ∀u∈Ico 0 d,
        Φ u∈H.originalCenteredAffineDomain z ∧ ∃a:ℝ,0<a ∧ H.originalCenteredAffinePhase z (Φ u)=phaseOut p (j (y,u),a • v u):=by
  intro V E j W
  let G:=coordTensor H.g p
  let e:=extChartAt STModel p
  obtain ⟨κ,K⟩:=A.the_true_native_foot_of_each_physical_bifurcate_face_owns_a_single_smooth_nonaffinity_for_its_own_clock_and_its_true_pregeodesic_equation_extends_to_the_whole_closed_half_including_the_original_corner
  have R:=A.each_true_corner_foot_writer_is_really_a_rank_three_immersion_in_its_original_physical_chart_and_its_clock_annihilates_all_tangent_vectors_on_the_original_closed_side
  have nr:∀ᶠ v:E in 𝓝 0,ContDiffAt ℝ ∞ κ v ∧ ContDiffAt ℝ ∞ j v ∧ (0≤v.2→immersionA G j v W=κ v • fderiv ℝ j v W) ∧ j v∈e.target:=by
    filter_upwards [K,R] with v kc rc
    exact ⟨kc.1,kc.2.1,kc.2.2,e.map_source rc.1⟩
  obtain ⟨r,rp,inside⟩:=Metric.mem_nhds_iff.mp nr
  let d:=r/2
  have dp:0<d:=half_pos rp
  refine ⟨d,dp,?_⟩
  intro y hy v z
  let line:=fun t:ℝ=>(y,t)
  have good(t:ℝ)(ht:t∈Icc (-d) d):ContDiffAt ℝ ∞ κ (y,t) ∧ ContDiffAt ℝ ∞ j (y,t) ∧ (0≤t→immersionA G j (y,t) W=κ (y,t) • v t) ∧ j (y,t)∈e.target:=by
    apply inside
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,Real.norm_eq_abs]
    exact max_lt (hy.trans (half_lt_self rp)) ((abs_le.mpr ht).trans_lt (half_lt_self rp))
  have dl(t:ℝ):HasDerivAt line W t:=(hasDerivAt_const t y).prodMk (hasDerivAt_id' t)
  have ck:ContinuousOn (κ ∘ line) (Icc (-d) d):=fun t ht=>((good t ht).1.continuousAt.comp (f:=line) (dl t).continuousAt).continuousWithinAt
  apply H.the_physical_bifurcate_generator_with_its_true_closed_half_jet_is_read_with_the_original_initial_vector_and_positive_scale_in_the_whole_attained_outgoing_native_clock p (j ∘ line) v (κ ∘ line) d dp (fun t ht=>(good t (Ioo_subset_Icc_self ht)).2.2.2) ck
  · intro t ht
    exact ((good t (Ioo_subset_Icc_self ht)).2.1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (dl t)
  intro t ht pos
  obtain ⟨_,reg,pre,_⟩:=good t (Ioo_subset_Icc_self ht)
  have jdiff:DifferentiableAt ℝ (fderiv ℝ j) (y,t):=(reg.fderiv_right (m:=1) (by simp)).differentiableAt (by decide)
  have h:HasDerivAt v (fderiv ℝ (fderiv ℝ j) (y,t) W W) t:=by
    let B:E→(E→L[ℝ]SpaceTimeModel):=fderiv ℝ j
    let dB:E→L[ℝ](E→L[ℝ]SpaceTimeModel):=fderiv ℝ B (line t)
    let ev:(E→L[ℝ]SpaceTimeModel)→L[ℝ]SpaceTimeModel:=ContinuousLinearMap.apply ℝ SpaceTimeModel W
    have exactB:HasFDerivAt B dB (line t):=jdiff.hasFDerivAt
    have db:HasDerivAt (B ∘ line) (dB W) t:=HasFDerivAt.comp_hasDerivAt (l:=B) (l':=dB) (f:=line) (f':=W) t exactB (dl t)
    change HasDerivAt (ev ∘ (B ∘ line)) (ev (dB W)) t
    exact HasFDerivAt.comp_hasDerivAt (l:=ev) (f:=B ∘ line) (f':=dB W) t ev.hasFDerivAt db
  have eq:fderiv ℝ (fderiv ℝ j) (y,t) W W+chartGamma G (j (y,t)) (v t) (v t)=κ (y,t) • v t:=
    (immersionSecond_apply G j (y,t) W W).symm.trans ((immersionSecond_diagonal G j (y,t) W).trans (pre pos))
  exact h.congr_deriv (eq_sub_iff_add_eq.mpr eq)
end ClassificationInput.OriginalOneSideCornerJetBox.ActualPhysicalFootChart
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.ActualPhysicalFootChart.the_actual_closed_corner_foot_flow_has_one_uniform_angular_disk_and_one_outgoing_native_width_filled_by_the_true_maximal_affine_generators_with_their_own_angular_origins
