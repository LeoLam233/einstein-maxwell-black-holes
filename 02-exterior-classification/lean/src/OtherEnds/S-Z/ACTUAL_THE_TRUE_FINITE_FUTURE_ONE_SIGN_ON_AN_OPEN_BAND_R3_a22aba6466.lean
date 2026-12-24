import DOC_CAUSAL_RESTRICTION_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_FIXED_LINE_BARRIER_COMMUNICATION
import TOD6_OTHER_END_ACTUAL_A_CONTINUOUS_PIECE_WITH_FUTURE_DERIVATIVE_ON_ONE_OPEN_LEVEL_BAND_CANNOT_CROSS_ITS_MIDDLE_LEVEL_DOWNWARDS_INCLUDING_ENDPOINT_CONTACTS_R2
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

theorem ClassificationInput.the_original_chronological_relation_cannot_cross_a_true_oriented_scalar_band_in_the_reverse_direction
    (H:ClassificationInput (M:=M) (S:=S)) (P:M→ℝ) {l s r:ℝ}
    (ls:l<s) (sr:s<r) (dP:∀ x∈H.outside,MDifferentiableAt STModel RModel P x)
    (direction:∀ x∈H.outside,P x∈Ioo l r→∀v,FutureTimelike H.g H.timeDirection x v→
      0≤(show ℝ from mfderiv STModel RModel P x v))
    {p q:M} (h:Chronological H.g H.timeDirection p q) (hp:p∈H.outside) (hq:q∈H.outside):
    s≤P p→s≤P q:=by
  have piece (a b:M)(ha:a∈H.outside)(hb:b∈H.outside)(k:TimelikePiece H.g H.timeDirection a b)
      (sa:s≤P a):s≤P b:=by
    obtain ⟨γ,ga,gb,hc,vel⟩:=k
    have inside:MapsTo γ (Icc (0:ℝ) 1) H.outside:=by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with eq|tl
      · rwa [←eq,ga]
      rcases eq_or_lt_of_le ht.2 with eq|tr
      · rwa [eq,gb]
      have left:=timelikePiece_positiveAffineCut H.g H.timeDirection γ (a:=0) (b:=t) le_rfl tl ht.2 hc vel
      have right:=timelikePiece_positiveAffineCut H.g H.timeDirection γ (a:=t) (b:=1) ht.1 tr le_rfl hc vel
      rw [ga] at left
      rw [gb] at right
      exact chronoPastFuture_mem_of_between H.g H.timeDirection H.saturatedEnd ha hb
        (Relation.TransGen.single left) (Relation.TransGen.single right)
    let F:=P ∘ γ
    have pc:ContinuousOn P H.outside:=fun x hx=>(dP x hx).continuousAt.continuousWithinAt
    have fc:ContinuousOn F (Icc (0:ℝ) 1):=pc.comp hc inside
    have st:s≤F 0:=by simpa only [F,comp_apply,ga] using sa
    have out:=an_actual_continuous_piece_with_nonnegative_velocity_on_one_open_value_band_preserves_its_middle_closed_superlevel
      F ls sr fc (fun t ht hbnd=>by
        obtain ⟨jt,ft⟩:=vel t ht
        have hmem:=inside (Ioo_subset_Icc_self ht)
        have m:=dP _ hmem
        have fd:DifferentiableAt ℝ F t:=mdifferentiableAt_iff_differentiableAt.mp (m.comp t jt)
        have ev: fderiv ℝ F t 1=mfderiv STModel RModel P (γ t) (velocity γ t):=by
          change fderiv ℝ (P ∘ γ) t 1=_
          rw [←mfderiv_eq_fderiv,mfderiv_comp t m jt]
          rfl
        exact ⟨fd,by rw [fd.hasFDerivAt.hasDerivAt.deriv,ev];exact direction _ hmem hbnd _ ft⟩) st
    simpa only [F,comp_apply,gb] using out
  change Relation.TransGen (TimelikePiece H.g H.timeDirection) p q at h
  induction h with
  | single k =>exact piece _ _ hp hq k
  | @tail m b pm mb ih =>
    have hm:m∈H.outside:=chronoPastFuture_mem_of_between H.g H.timeDirection H.saturatedEnd hp hq pm (Relation.TransGen.single mb)
    exact fun sa=>piece m b hm hq mb (ih hm sa)
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_original_chronological_relation_cannot_cross_a_true_oriented_scalar_band_in_the_reverse_direction
