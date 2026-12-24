import C30RSeatEndsOriginalObserver
import C30RSeatEndsInvariantClock
import C30RSeatEndsGaugeRead
import C30RSeatEndsJointAffine
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

theorem revert_local_stationary_read_without_reversing_its_physical_affine_parameter
    (H:ClassificationInput (M:=M) (S:=S))(up:Bool)(t:ℝ)(z w:M×SpaceTimeModel)(a:ℝ×ℝ):
    let Q:=if up then H else H.horizonTimeReverse
    ActualAffineRead Q (Q.stationaryPhase t z) w a → ActualAffineRead H (H.stationaryPhase (orientedStationaryTime up t) z) w a:=by
  intro Q h
  cases up
  · let e:=H.horizonTimeReverse.stationaryPhase t z
    have common:=H.reversing_the_time_orientation_of_the_original_metric_preserves_the_whole_signed_maximal_affine_domain_and_the_exact_same_true_physical_event_and_velocity_for_each_launch e
    have dom:a.1∈H.originalCenteredAffineDomain e:=common.1 ▸ h.1
    exact ⟨dom,h.2.1,(common.2 dom).symm.trans h.2.2⟩
  · exact h

/-- One observer-normalized mark selects one measured all-time affine cocycle
on every compact invariant single-sign part. Only the actual section gives the
uniform time gap, and physical mark normalizations are allowed to vary freely. -/
theorem the_normalized_physical_drifts_on_every_original_compact_invariant_ordinary_region_give_one_measured_cocycle
    {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
    (F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
    (flow:Continuous (fun w:ℝ×edgeOf R.sectionSet=>F w.1 w.2))(zF:∀x,F 0 x=x)(gF:∀s t x,F (s+t) x=F s (F t x))
    (v:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))(mv:H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) v)
    (routes:∀s x,Relation.ReflTransGen H.OriginalSignedGeneratorReadStep ((v x).1,H.stationaryPhase s (v x).2) (v (F s x)))
    (C:Set (edgeOf R.sectionSet))(compact:IsCompact C)(fixed:∀s (x:C),F s x.val∈C)
    (up:Bool)(ord:∀l∈C,l.val.point∈(if up then H.Hplus else H.Hminus))
    (W:(p:M)→TVec p)(future:∀x:edgeOf R.sectionSet, let Q:=if up then H else H.horizonTimeReverse; FutureTimelike Q.g Q.timeDirection x.val.point (W x.val.point)):
    let Q:=if up then H else H.horizonTimeReverse
    let P:=fun (s:ℝ)(x:C)=>(⟨F s x.val,fixed s x⟩:C)
    let L:=fun x:C=>(x.val.val.point,horizonObserverNormalize (Q.g x.val.val.point) (v x.val).2.2 (W x.val.val.point))
    ∃d:ℝ→C→ℝ×ℝ, (∀s y,let z:=H.stationaryPhase s (L (P (-s) y))
       ActualAffineRead H (L y) z (d s y) ∧ ∀b,ActualAffineRead H (L y) z b→b=d s y) ∧
      (∀y,d 0 y=(0,1)) ∧
      (∀s t y,d (s+t) (P (s+t) y)=affinePairComposition (d s (P s (P t y))) (d t (P t y))) ∧
      (∀t y b,ActualAffineRead Q (Q.stationaryPhase t (L y)) (L (P (orientedStationaryTime up t) y)) b →
        reverseRead b=d (orientedStationaryTime up t) (P (orientedStationaryTime up t) y)) ∧
      ∃A>0,∀s t:ℝ,A≤(if up then t-s else s-t)→∀y:C,(d s y).1<(d t y).1:=by
  classical
  intro Q P L
  let k:=fun x:C=>(v x.val).2
  obtain ⟨b,real,_,zp,gp,r,zero,A,ap,adv⟩:=
    the_actual_global_mixed_action_on_any_compact_invariant_ordinary_sign_set_has_its_unique_physical_affine_reads_and_uniform_strict_advance R F flow zF gF v mv routes C compact fixed up ord
  have actual(y:C):y.val.val.point∈Q.Hplus:=by
    have h:=ord y.val y.property
    cases up
    · exact ⟨H.horizonTimeReverse_future_horizon.symm ▸ h.1,H.horizonTimeReverse_chronoFuture.symm ▸ h.2⟩
    · exact h
  have norm(y:C):∃a:ℝ,0<a ∧ L y=phaseScale a (k y):=by
    obtain ⟨a,ap,sc⟩:=(Q.normalizing_either_native_clock_direction_of_a_genuine_ordinary_ray_by_any_future_observer_gives_a_positive_multiple_of_every_intrinsic_future_mark_and_the_same_original_affine_relation y.val.val.point (actual y) (k y).2 (k y).2 (W y.val.val.point) (real y).2.2 (Or.inl (real y).2.2) (future y.val)).1
    exact ⟨a,ap,Prod.ext (real y).1.symm sc⟩
  choose α ah scale using norm
  obtain ⟨paid,base,strict⟩:=a_positive_physical_change_of_intrinsic_scale_preserves_every_actual_read_of_the_entire_stationary_sheet H k P b α ah zp zero r up A adv
  let d:=fun s y=>originalAffineGaugeRead (α y) (α (P (-s) y)) (b s y)
  have rd(s:ℝ)(y:C):let z:=H.stationaryPhase s (L (P (-s) y)); ActualAffineRead H (L y) z (d s y) ∧ ∀b,ActualAffineRead H (L y) z b→b=d s y:=by
    intro z
    dsimp only [z]
    rw [scale y,scale (P (-s) y)]
    exact paid s y
  have gp₁(s t:ℝ)(y:C):P (s+t) y=P s (P t y):=gp s t y
  have zp₁(y:C):P 0 y=y:=zp y
  have law:=genuine_stationary_read_cocycle H L P d zp gp rd
  refine ⟨d,rd,base,?_,?_,A,ap,strict⟩
  · intro s t y
    rw [gp₁];exact law s t (P t y)
  · intro t y b clock
    let s:=orientedStationaryTime up t
    have x:=actual_read_reverses (revert_local_stationary_read_without_reversing_its_physical_affine_parameter H up t _ _ b clock)
    apply (rd s (P s y)).2
    have back:P (-s) (P s y)=y:=by rw [←gp₁,neg_add_cancel,zp₁]
    rw [back];exact x
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_normalized_physical_drifts_on_every_original_compact_invariant_ordinary_region_give_one_measured_cocycle
