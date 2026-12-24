import TOD6_OTHER_END_ACTUAL_THE_TRUE_FINITE_FUTURE_TIMELIKE_CHAINS_IN_THE_ORIGINAL_DOC_PRESERVE_A_CLOSED_SUPERLEVEL_WHEN_ITS_PHYSICAL_DIFFERENTIAL_HAS_ONE_SIGN_ON_AN_OPEN_BAND_R3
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

theorem ClassificationInput.the_original_two_way_far_line_propagates_its_high_scalar_side_throughout_the_DOC_for_either_uniform_orientation_of_one_true_timelike_band
    (H:ClassificationInput (M:=M) (S:=S)) (x:SpaceModel) (hx:H.R<‖x‖)
    (P:M→ℝ) {l s r:ℝ} (ls:l<s) (sr:s<r)
    (dP:∀p∈H.outside,MDifferentiableAt STModel RModel P p)
    (far:∀t,s<P (H.flow.eval t (H.selectedEnd.ι x)))
    (direction:(∀p∈H.outside,P p∈Ioo l r→∀v,FutureTimelike H.g H.timeDirection p v→0≤(show ℝ from mfderiv STModel RModel P p v))
        ∨ (∀p∈H.outside,P p∈Ioo l r→∀v,FutureTimelike H.g H.timeDirection p v→(show ℝ from mfderiv STModel RModel P p v)≤0)):
    ∀p∈H.outside,s≤P p:=by
  let line:=fun t:ℝ=>H.flow.eval t (H.selectedEnd.ι x)
  have sat (t:ℝ):line t∈H.saturatedEnd:=⟨t,_,⟨x,hx,rfl⟩,rfl⟩
  have lin (t:ℝ):line t∈H.outside:=by
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩:=H.actualOriginalTail_sandwich x hx (line t) (sat t)
    exact ⟨⟨line b,sat b,hb⟩,⟨line a,sat a,ha⟩⟩
  obtain ⟨_,_,_,reach⟩:=H.horizon_actual_fixed_line_barrier_and_communication x hx
  intro p hp
  obtain ⟨⟨a,pa⟩,⟨b,pb⟩⟩:=reach p hp
  rcases direction with pos|neg
  · exact H.the_original_chronological_relation_cannot_cross_a_true_oriented_scalar_band_in_the_reverse_direction
      P ls sr dP pos pa (lin a) hp (far a).le
  · let N:ℝ→L[ℝ]ℝ:=-ContinuousLinearMap.id ℝ ℝ
    have nval (u:ℝ):N u= -u:=rfl
    have nd(u:ℝ):MDifferentiableAt RModel RModel N u:=mdifferentiableAt_iff_differentiableAt.mpr N.differentiableAt
    have nP(y:M)(hy:y∈H.outside):MDifferentiableAt STModel RModel (N ∘ P) y:=(nd _).comp y (dP _ hy)
    have nsign(y:M)(hy:y∈H.outside)(hband:(N ∘ P) y∈Ioo (-r) (-l))
        (v:TVec y)(hv:FutureTimelike H.g H.timeDirection y v):
        0≤(show ℝ from mfderiv STModel RModel (N ∘ P) y v):=by
      change -r < -P y ∧ -P y < -l at hband
      have hb:P y∈Ioo l r:=⟨neg_lt_neg_iff.mp hband.2,neg_lt_neg_iff.mp hband.1⟩
      rw [mfderiv_comp_apply y (nd _) (dP _ hy),mfderiv_eq_fderiv,N.hasFDerivAt.fderiv,nval]
      exact neg_nonneg.mpr (neg y hy hb v hv)
    by_contra! low
    have hfinish:=H.the_original_chronological_relation_cannot_cross_a_true_oriented_scalar_band_in_the_reverse_direction
      (N ∘ P) (neg_lt_neg sr) (neg_lt_neg ls) nP nsign pb hp (lin b) (neg_le_neg low.le)
    change -s≤ -P (H.flow.eval b (H.selectedEnd.ι x)) at hfinish
    exact (not_le_of_gt (far b)) (neg_le_neg_iff.mp hfinish)
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_original_two_way_far_line_propagates_its_high_scalar_side_throughout_the_DOC_for_either_uniform_orientation_of_one_true_timelike_band
