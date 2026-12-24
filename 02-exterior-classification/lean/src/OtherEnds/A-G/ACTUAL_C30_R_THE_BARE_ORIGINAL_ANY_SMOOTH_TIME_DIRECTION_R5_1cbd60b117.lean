import TOD6_OTHER_END_ACTUAL_C30R_ALL_GENUINE_FUTURE_NULL_ORIGINAL_SHEET_ARCS_AT_AN_ORDINARY_POINT_PICK_ONE_PROJECTIVE_PHASE_INDEPENDENT_OF_THEIR_PHYSICAL_SCREEN_CHART_R4
import TOD6_OTHER_END_ACTUAL_THE_BARE_ORDINARY_PHYSICAL_HORIZON_POSSESSES_ONE_NATIVE_SCREEN_ROOM_WITH_FIXED_OPEN_ALL_ORDERS_SMOOTHNESS_TRUE_METRIC_ROWS_AND_THE_EXACT_SAME_GENERATOR_EQUIVALENCE_R6
import DOC_ACTUAL_NULL_ENERGY_CORE_R2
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

theorem ClassificationInput.the_original_true_generator_at_every_ordinary_future_horizon_event_is_realized_by_a_native_horizon_arc_and_is_independent_of_the_chosen_local_room
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (ordinary:p∈H.Hplus):
    ∃k:TVec p,H.trueOrientedOrdinaryHorizonVelocity p k ∧ ∀l:TVec p,H.trueOrientedOrdinaryHorizonVelocity p l →
      (∃a:ℝ,0<a ∧ l=a • k) ∧ horizonObserverNormalize (H.g p) l (H.timeDirection p)=
        horizonObserverNormalize (H.g p) k (H.timeDirection p) ∧ H.originalSameOrientedAffineGenerator (p,l) (p,k):=by
  obtain ⟨A⟩:=H.the_original_ordinary_null_sheet_produces_a_genuine_foliation_room_which_is_smooth_on_fixed_open_neighborhoods_and_reads_the_same_actual_screen_metric p ordinary
  let c:=fun t:ℝ=>A.toPhysical (t,0)
  let k:TVec p:=velocity c 0
  have c0:c 0=p:=A.to_zero
  have jets:MDifferentiableAt RModel STModel c 0 ∧ k≠0 ∧ H.g (c 0) k k=0:=A.native_face.self_of_nhds.2.2 rfl
  have nul:H.g p k k=0:=c0 ▸ jets.2.2
  have zero:H.g p k (H.timeDirection p)≠0:=by
    intro h
    exact (not_lt_of_ge (actualLorentz_causalPerp_nonnegative H.g H.lorentz p k (H.timeDirection p) jets.2.1 nul.le h)) (H.timelike_direction p)
  let e:=extChartAt STModel p
  have src:c 0∈e.source:=c0.symm ▸ mem_extChartAt_source p
  have ec:MDifferentiableAt STModel STModel e (c 0):=mdifferentiableAt_extChartAt (I:=STModel) (x:=p) (by simpa only [e,extChartAt_source] using src)
  have d:DifferentiableAt ℝ (e∘c) 0:=mdifferentiableAt_iff_differentiableAt.mp (ec.comp 0 jets.1)
  have one:fderiv ℝ (e∘c) 0 1=chartForward p (c 0) (velocity c 0):=by
    rw [←mfderiv_eq_fderiv,mfderiv_comp 0 ec jets.1];rfl
  have coord:HasDerivAt (e∘c) (chartForward p p k) 0:=by
    have h:HasDerivAt (e∘c) (chartForward p (c 0) (velocity c 0)) 0:=one ▸ d.hasFDerivAt.hasDerivAt
    rw [show chartForward p (c 0) (velocity c 0)=chartForward p p k by change chartForward p (c 0) k=_;rw [c0]] at h
    exact h
  have ins:Tendsto (fun t:ℝ=>(t,(0:(ℝ×ℝ)×ℝ))) (𝓝 0) (𝓝 (0:OriginalGeneratorTubeParameters)):=
    (continuousAt_id.prodMk continuousAt_const).tendsto
  have stay:∀ᶠ t in 𝓝 (0:ℝ),c t∈H.HplusClosed:=(ins.eventually A.native_face).mono (fun _ h=>h.2.1.mpr rfl)
  have hit:∃u:TVec p,H.trueOrientedOrdinaryHorizonVelocity p u:=by
    rcases lt_or_gt_of_ne zero with f|f
    · exact ⟨k,nul,f,c,c0,jets.1.continuousAt,stay,coord⟩
    · let m:=fun t:ℝ=> -t
      have md:HasDerivAt m (-1) (0:ℝ):=(hasDerivAt_id' 0).neg
      have mt:Tendsto m (𝓝 0) (𝓝 0):=by simpa only [m,neg_zero] using md.continuousAt.tendsto
      have cc:ContinuousAt c (m 0):=by simpa only [m,neg_zero] using jets.1.continuousAt
      refine ⟨-k,?_,?_,c∘m,?_,cc.comp (f:=m) md.continuousAt,mt.eventually stay,?_⟩
      · simpa only [map_neg,neg_apply,neg_neg] using nul
      · simpa only [map_neg,neg_apply,neg_lt_zero] using f
      · simpa only [Function.comp_apply,m,neg_zero] using c0
      · have h:HasDerivAt (e∘c) (chartForward p p k) (m 0):=by simpa only [m,neg_zero] using coord
        change HasDerivAt ((e∘c)∘m) (chartForward p p (-k)) 0
        exact (h.scomp 0 md).congr_deriv (by rw [neg_one_smul,map_neg])
  obtain ⟨u,hu⟩:=hit
  refine ⟨u,hu,fun l hl=>H.the_actual_future_null_velocities_of_all_horizon_arcs_through_the_same_ordinary_event_have_a_unique_observer_normalization_and_the_same_true_oriented_affine_phase_class p ordinary l u hl hu⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_original_true_generator_at_every_ordinary_future_horizon_event_is_realized_by_a_native_horizon_arc_and_is_independent_of_the_chosen_local_room
