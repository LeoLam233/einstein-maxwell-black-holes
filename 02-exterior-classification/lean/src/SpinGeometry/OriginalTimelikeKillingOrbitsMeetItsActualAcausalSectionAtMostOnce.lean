import DOC_ACTUAL_FLOWBOX_ORBIT_PROJECTION_R2
import DOC_STATIONARY_CLOCK_R2
import DOC_ACTUAL_ORIGINAL_ORBIT_TOPOLOGY_R2
import STATIONARY_GENERATOR_PUSHFORWARD

/-!
In the truly static branch an original stationary orbit is a timelike
line. It meets an actual acausal section at most once, independent of any
signed-degree counting theorem for non-timelike Killing orbits.
-/
namespace EMClassification
open Set
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
    [TopologicalSpace S] [ChartedSpace SpaceModel S]
    [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

private theorem true_future_positive_affine_scale (H:ClassificationInput (M:=M) (S:=S))
    {x:M} {w:TVec x} (f:FutureTimelike H.g H.timeDirection x w)
    {a:ℝ} (ha:0<a) : FutureTimelike H.g H.timeDirection x (a • w) := by
  constructor
  · simpa [map_smul,smul_eq_mul,mul_assoc] using
      mul_neg_of_pos_of_neg ha (mul_neg_of_pos_of_neg ha f.1)
  · simpa [map_smul,smul_eq_mul] using mul_neg_of_pos_of_neg ha f.2

private theorem true_signed_stationary_affine_chronology (H:ClassificationInput (M:=M) (S:=S))
    (x:M) (a b:ℝ)
    (positive:∀s,FutureTimelike H.g H.timeDirection (H.flow.eval s x) ((b-a) • H.T (H.flow.eval s x))) :
    Chronological H.g H.timeDirection (H.flow.eval a x) (H.flow.eval b x) := by
  let c:ℝ→M:=fun s=>H.flow.eval s x
  let θ:=positiveAffineCut a b
  obtain ⟨smooth,velocity_eq⟩:=H.complete_generator x
  have ht:Continuous θ:=by unfold θ positiveAffineCut;fun_prop
  apply Relation.TransGen.single
  refine ⟨c∘θ,?_,?_,(smooth.continuous.comp ht).continuousOn,?_⟩
  · simp [c,θ,positiveAffineCut]
  · change c (a+(b-a)*1)=c b
    exact congrArg c (by ring)
  · intro s _
    have dc:MDifferentiableAt RModel STModel c (θ s):=smooth.contMDiffAt.mdifferentiableAt (by simp)
    have dt:MDifferentiableAt RModel RModel θ s:=
      mdifferentiableAt_iff_differentiableAt.mpr (positiveAffineCut_hasDerivAt a b s).differentiableAt
    refine ⟨dc.comp s dt,?_⟩
    change FutureTimelike H.g H.timeDirection (c (θ s)) (velocity (c∘θ) s)
    rw [velocity_positiveAffineCut c a b s dc]
    change FutureTimelike H.g H.timeDirection (H.flow.eval (θ s) x) ((b-a) • velocity c (θ s))
    rw [velocity_eq (θ s)]
    exact positive (θ s)

theorem ClassificationInput.either_original_time_orientation_of_a_real_timelike_Killing_line_orders_every_two_different_events_on_that_line
    (H:ClassificationInput (M:=M) (S:=S)) (x:M)
    (timelike:H.g x (H.T x) (H.T x)<0) {a b:ℝ} (ab:a<b) :
    Chronological H.g H.timeDirection (H.flow.eval a x) (H.flow.eval b x) ∨
      Chronological H.g H.timeDirection (H.flow.eval b x) (H.flow.eval a x) := by
  have pushed(t:ℝ):mfderiv STModel STModel (H.flow.eval t) x (H.T x)=H.T (H.flow.eval t x) :=
    stationaryGenerator_pushforward H.flow H.T H.complete_generator t x
      ((H.metric_stationary t).1.contMDiffAt.mdifferentiableAt (by simp))
  by_cases s:H.g x (H.T x) (H.timeDirection x)<0
  · apply Or.inl
    apply actualStationaryLine_chronological H.g H.timeDirection H.flow H.T H.complete_generator x _ ab
    intro t
    have h:=H.stationary_futureTimelike t x (H.T x) (show FutureTimelike H.g H.timeDirection x (H.T x) from ⟨timelike,s⟩)
    rwa [pushed t] at h
  · apply Or.inr
    have nz:=actualTimelike_pair_ne_zero H.g H.lorentz x (H.T x) (H.timeDirection x) timelike (H.timelike_direction x)
    have strict:0<H.g x (H.T x) (H.timeDirection x):=lt_of_le_of_ne (le_of_not_gt s) (Ne.symm nz)
    have negF:FutureTimelike H.g H.timeDirection x (-H.T x) := by
      constructor
      · simpa only [map_neg,ContinuousLinearMap.neg_apply,neg_neg] using timelike
      · simpa only [map_neg,ContinuousLinearMap.neg_apply] using (neg_lt_zero.mpr strict)
    apply true_signed_stationary_affine_chronology H x b a
    intro t
    have negAt:=H.stationary_futureTimelike t x (-H.T x) negF
    rw [map_neg,pushed t] at negAt
    have h:=true_future_positive_affine_scale H negAt (sub_pos.mpr ab)
    have col:(a-b) • H.T (H.flow.eval t x)=(b-a) • (-H.T (H.flow.eval t x)) := by
      rw [smul_neg,←neg_smul,neg_sub]
    rw [col]
    exact h

theorem ClassificationInput.a_true_acausal_set_is_injective_under_its_own_original_orbit_projection_when_its_Killing_field_is_timelike
    (H:ClassificationInput (M:=M) (S:=S)) (G:Set H.outside)
    (acausal:∀ x y:H.outside,x∈G→y∈G→CausalIn H.g H.timeDirection H.outside x y→x=y)
    (timelike:∀x∈G,H.g x.val (H.T x.val) (H.T x.val)<0) :
    Set.InjOn H.actualOrbitProjection G := by
  intro x xG y yG h
  obtain ⟨t,ht⟩:=(actualOrbitRelation H.flow H.outside (fun t _ hx=>H.outside_stationary t hx) x y).mp h
  have eq:H.flow.eval t x.val=y.val:=congrArg Subtype.val ht
  by_cases e:t=0
  · subst t
    exact Subtype.ext ((H.flow.zero x.val).symm.trans eq)
  rcases lt_or_gt_of_ne e with neg|pos
  · rcases H.either_original_time_orientation_of_a_real_timelike_Killing_line_orders_every_two_different_events_on_that_line x.val (timelike x xG) neg with xy|yx
    · rw [eq,H.flow.zero] at xy
      exact (acausal y x yG xG (H.outside_causal_of_chronological xy)).symm
    · rw [eq,H.flow.zero] at yx
      exact acausal x y xG yG (H.outside_causal_of_chronological yx)
  · rcases H.either_original_time_orientation_of_a_real_timelike_Killing_line_orders_every_two_different_events_on_that_line x.val (timelike x xG) pos with xy|yx
    · rw [eq,H.flow.zero] at xy
      exact acausal x y xG yG (H.outside_causal_of_chronological xy)
    · rw [eq,H.flow.zero] at yx
      exact (acausal y x yG xG (H.outside_causal_of_chronological yx)).symm

end
end EMClassification

#print axioms EMClassification.ClassificationInput.either_original_time_orientation_of_a_real_timelike_Killing_line_orders_every_two_different_events_on_that_line
#print axioms EMClassification.ClassificationInput.a_true_acausal_set_is_injective_under_its_own_original_orbit_projection_when_its_Killing_field_is_timelike
