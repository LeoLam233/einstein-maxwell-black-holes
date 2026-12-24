import TOD6_OTHER_END_ACTUAL_IN_ONE_CONNECTED_INTERVAL_OF_ACTUAL_ORDINARY_HORIZON_LABELS_LOCALLY_UNCHANGED_PHYSICAL_SCREEN_READINGS_FORCE_A_FINITE_CHAIN_OF_GENUINE_NONNULL_GENERATOR_SEGMENTS_R2
import TOD6_OTHER_END_ACTUAL_THE_TRANSVERSE_CHANGE_OF_ACTUAL_ORDINARY_GENERATOR_LABELS_INDUCED_BY_EVERY_REAL_KILLING_TRANSLATION_IS_ORTHOGONAL_IN_THE_TWO_PHYSICAL_SCREEN_FRAMES_WITHOUT_AN_ASSUMED_ANGULAR_ACTION_R7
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

theorem ClassificationInput.every_true_fixed_stationary_translation_transports_the_entire_finite_chain_of_original_nonzero_null_segments_with_the_same_original_physical_metric
    (H:ClassificationInput (M:=M) (S:=S)) (s:ℝ) {x y:M} (q:OriginalTrueOrdinaryGeneratorChain H x y):
    OriginalTrueOrdinaryGeneratorChain H (H.flow.eval s x) (H.flow.eval s y):=by
  let f:=H.flow.eval s
  let g:=H.flow.eval (-s)
  have df(a:M):MDifferentiableAt STModel STModel f a:=(H.metric_stationary s).1.contMDiffAt.mdifferentiableAt (by simp)
  have dg(a:M):MDifferentiableAt STModel STModel g a:=(H.metric_stationary (-s)).1.contMDiffAt.mdifferentiableAt (by simp)
  induction q with
  | stay a => exact OriginalTrueOrdinaryGeneratorChain.stay _
  | reverse _ ih => exact ih.reverse
  | append _ _ ih jh => exact ih.append jh
  | segment c a b real =>
    have back:g ∘ (f ∘ c)=c:=by
      funext t
      change H.flow.eval (-s) (H.flow.eval s (c t))=c t
      rw [←H.flow.add,neg_add_cancel,H.flow.zero]
    apply OriginalTrueOrdinaryGeneratorChain.segment (H:=H) (f ∘ c) a b
    intro t ht
    obtain ⟨face,sm,nz,nn⟩:=real t ht
    have moving:MDifferentiableAt RModel STModel (f ∘ c) t:=(df _).comp t sm
    have v:velocity (f ∘ c) t=mfderiv STModel STModel f (c t) (velocity c t):=by
      unfold velocity
      rw [mfderiv_comp t (df _) sm];rfl
    have non:velocity (f ∘ c) t≠0:=by
      intro h
      have vb:velocity (g ∘ (f ∘ c)) t=mfderiv STModel STModel g ((f ∘ c) t) (velocity (f ∘ c) t):=by
        unfold velocity
        rw [mfderiv_comp t (dg _) moving];rfl
      rw [h,map_zero] at vb
      rw [back] at vb
      exact nz vb
    refine ⟨H.actual_Hplus_closed_stationary s face,moving,non,?_⟩
    change H.g (H.flow.eval s (c t)) (velocity (f ∘ c) t) (velocity (f ∘ c) t)=0
    rw [v]
    exact ((H.metric_stationary s).2 (c t) (velocity c t) (velocity c t)).symm.trans nn
end
end EMClassification
#print axioms EMClassification.ClassificationInput.every_true_fixed_stationary_translation_transports_the_entire_finite_chain_of_original_nonzero_null_segments_with_the_same_original_physical_metric
