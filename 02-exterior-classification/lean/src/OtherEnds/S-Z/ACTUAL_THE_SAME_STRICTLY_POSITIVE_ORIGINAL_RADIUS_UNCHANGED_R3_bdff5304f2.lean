import TOD6_OTHER_END_ACTUAL_THE_VERY_SAME_RAW_ALL_TIME_TUBE_ATLAS_FRAME_ORBITS_HAVE_THEIR_OWN_PHYSICAL_CLOCK_BETWEEN_ONE_HALF_AND_TWO_AND_THE_SAME_BOUNDED_COVARIANT_DISK_RATE_AS_THE_AFFINE_PRIMITIVE
import TOD6_OTHER_END_ACTUAL_THE_FIRST_EXPONENTIAL_DISK_CURVE_AND_ITS_PARALLEL_RADIAL_GENERATOR_RESTART_AT_THE_IDENTICAL_PHYSICAL_MARKED_STATE_FOR_EVERY_LAUNCH_WITH_ONE_TIME_GERM
import TOD6_OTHER_END_ACTUAL_THE_VELOCITY_OF_A_TRUE_PHYSICAL_CURVE_IS_UNCHANGED_BY_RESTARTING_ITS_GERM_AT_THE_SAME_EVENT_AND_A_NONZERO_NULL_CLOCK_PAYS_ITS_OWN_MANIFOLD_DIFFERENTIABILITY_R4
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 5600
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
/-- Same true disk radius and same ratio of the physical time column
against the true transported radial null, for all unbounded orbit times. -/
def ClassificationInput.OwnsOriginalPositiveClockThroughoutEveryRealTubeTime
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} (γ:P→ℝ→M)
    (L:(q:M)→TVec q) (E:P→Fin 2→ℝ→SpaceTimeModel) : Prop :=
  ∃ δ>0,∀ a:ℝ×ℝ,‖a‖<δ → ∀ z:P,∀ t:ℝ,
    let B:=H.originalMarkedOrbitDisk (γ z) (E z) a
    let K:=H.originalMarkedOrbitRadial (γ z) L (E z) (a,t)
    let J:=velocity B t
    let d:=H.g (B t) (H.timeDirection (B t)) K
    let α:=H.g (B t) (H.timeDirection (B t)) J/d
    MDifferentiableAt RModel STModel B t ∧ d≠0 ∧ 1/2<α ∧ α<2 ∧ J=α • K

theorem ClassificationInput.other_end_actual_positive_original_disk_clock_and_true_nondegenerate_velocity_survive_all_restarts_at_exactly_the_same_radius
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} (γ:P→ℝ→M) (hγ:∀ z,Continuous (γ z))
    (L W:(q:M)→TVec q) (E:P→Fin 2→ℝ→SpaceTimeModel) (σ:P→ℝ→P)
    (hR:∀ z:P,∀ s:ℝ,γ z s=γ (σ z s) 0 ∧ ∀ i:Fin 2,E z i s=E (σ z s) i 0)
    (hDyn:∀ z:P,∀ p:M,∀ s:ℝ,γ z s∈(extChartAt STModel p).source →
      let Z:=writtenOriginalMarkedFrame (γ z) L (E z) p
      let G:=originalMarkedFrameField (coordTensor H.g p) (horizonFrameWrittenCovector (fun q:M => -(H.g q (W q))) p)
      HasDerivAt Z (G (Z s)) s ∧ ContDiffAt ℝ ∞ G (Z s))
    (hI:H.OwnsRealPositiveClockOnTheseMarkedOrbits γ L E) :
      H.OwnsOriginalPositiveClockThroughoutEveryRealTubeTime γ L E := by
  obtain ⟨δ,hδ,hPay⟩:=hI
  refine ⟨δ,hδ,?_⟩
  intro a ha z s
  let y:=σ z s
  let p:=γ z s
  let B:=H.originalMarkedOrbitDisk (γ z) (E z) a
  let C:=H.originalMarkedOrbitDisk (γ y) (E y) a
  let K:=H.originalMarkedOrbitRadial (γ z) L (E z) (a,s)
  let V:=H.originalMarkedOrbitRadial (γ y) L (E y) (a,0)
  let l:=fun q:M => H.g q (H.timeDirection q)
  let v:=velocity C 0
  let d:=l (C 0) V
  let c:=l (C 0) v/d
  have h0:d≠0 ∧ 1/2<c ∧ c<2 ∧ v=c • V:=hPay a ha y
  have hV:V≠0:=by
    intro h
    exact h0.1 ((congrArg (l (C 0)) h).trans (l (C 0)).map_zero)
  have hv:v≠0:=by
    have hp:0<c:=lt_trans (by norm_num : (0:ℝ)<1/2) h0.2.1
    exact h0.2.2.2.trans_ne (smul_ne_zero hp.ne' hV)
  have hd:=horizon_actual_nonzero_read_of_a_physical_curve_pays_its_manifold_differentiability C 0 hv
  have hs:p∈(extChartAt STModel p).source:=mem_extChartAt_source _
  obtain ⟨hCurve,hPt⟩:=H.other_end_actual_two_matching_original_marked_states_give_identical_first_disk_curve_germs_and_the_same_radial_transport_at_the_return
    p L W (γ z) (γ y) (hγ z) (hγ y) (E z) (E y) s 0 (hR z s).1 (hR z s).2 hs
    (hDyn z p) (fun t ht => (hDyn y p t ht).1)
  have he:∀ᶠ u in 𝓝 (0:ℝ),B (s+u)=C u:=by
    filter_upwards [hCurve] with u hu
    simpa only [zero_add] using hu a
  have hm:=horizon_actual_own_curve_restart_by_translation_has_identical_physical_velocity_at_different_original_times B C s he hd
  have hb:B s=C 0:=(hPt a).1
  have hk:K=V:=(hPt a).2
  have hj:(show SpaceTimeModel from velocity B s)=v:=hm.2
  have hD:l (B s) K=d:=congrArg₂ (fun (q:M) (k:SpaceTimeModel) => l q k) hb hk
  have hJ:l (B s) (velocity B s)=l (C 0) v:=congrArg₂ (fun (q:M) (k:SpaceTimeModel) => l q k) hb hj
  let α:=l (B s) (velocity B s)/(l (B s) K)
  have hα:α=c:=congrArg₂ (fun x y:ℝ => x/y) hJ hD
  change MDifferentiableAt RModel STModel B s ∧ l (B s) K≠0 ∧ 1/2<α ∧ α<2 ∧ velocity B s=α • K
  exact ⟨hm.1,hD.trans_ne h0.1,hα.symm ▸ h0.2.1,hα.symm ▸ h0.2.2.1,
    hj.trans (h0.2.2.2.trans (congrArg₂ (fun (c:ℝ) (k:SpaceTimeModel) => c • k) hα.symm hk.symm))⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_positive_original_disk_clock_and_true_nondegenerate_velocity_survive_all_restarts_at_exactly_the_same_radius
