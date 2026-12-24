import TOD6_OTHER_END_ACTUAL_REAL_PHYSICAL_SCALING_OF_THE_ORIGINAL_SCREEN_VELOCITY_COMMUTES_WITH_AFFINE_NORMALIZATION_AND_PRESERVES_THE_INITIAL_GENERATOR_R2
import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_LINEAR_FIRST_SCREEN_EXPONENTIAL_REMAINS_UNIFORMLY_SPACELIKE_WITH_ITS_TRUE_TWO_SPATIAL_DERIVATIVES_ON_ONE_DISK_OVER_THE_ENTIRE_COMPACT_INCOMING_FAMILY_R5
import TOD6_OTHER_END_ACTUAL_THE_CANONICAL_TRANSVERSE_ON_THE_ACTUAL_POSITIVE_BUT_NONORTHOGONAL_SCREEN_PLANE_IS_UNIQUE_AND_INDEPENDENT_OF_THE_AUXILIARY_OBSERVER
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1600000
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤:ENat):WithTop ENat) M]
  [IsManifold CutModel ((⊤:ENat):WithTop ENat) S]

theorem ClassificationInput.other_end_actual_same_compact_physical_first_gram_gives_the_unique_past_normal_of_its_actual_radial_phase
    (H:ClassificationInput (M:=M) (S:=S)) {P Q:Type*} [TopologicalSpace P] [CompactSpace P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] (b:P→M) (D:P→Q→L[ℝ]SpaceTimeModel) (e₁ e₂:Q)
    (hb:Continuous b) (hD:∀ x:P,ContinuousAt (fun y => (chartForward (b x) (b y)).comp (D y)) x)
    (h₀:∀ x:P,H.g (b x) (D x e₁) (D x e₁)=1 ∧ H.g (b x) (D x e₂) (D x e₂)=1 ∧
      H.g (b x) (D x e₁) (D x e₂)=0)
    (k:(x:P)→TVec (b x)) :
    let F:=fun (w:Q) (y:P) => H.actualExpBase (b y,D y w)
    let X:=fun (w:Q) (y:P) (d:Q) => mfderiv 𝓘(ℝ,Q) STModel (fun v => F v y) w d
    let K:=fun (w:Q) (y:P) => (H.generatorActualTransportEnd ((b y,D y w),k y)).2
    ∃ ε>0,∀ w:Q,‖w‖<ε → ∀ y:P,
      let q:=F w y
      let k':=K w y
      let X₁:=X w y e₁
      let X₂:=X w y e₂
      H.g q k' k'=0 → H.g q k' X₁=0 → H.g q k' X₂=0 → H.g q k' (H.timeDirection q)<0 →
      let N:=H.originalHorizonPhysicalTransverse q k' X₁ X₂ (H.timeDirection q)
      H.g q k' N=1 ∧ H.g q X₁ N=0 ∧ H.g q X₂ N=0 ∧ H.g q N N=0 ∧ 0<H.g q N (H.timeDirection q) ∧
        (∀ n:TVec q,H.g q k' n=1 → H.g q X₁ n=0 → H.g q X₂ n=0 → H.g q n n=0 → n=N) ∧
        ∀ W:TVec q,H.g q k' W≠0 → H.originalHorizonPhysicalTransverse q k' X₁ X₂ W=N := by
  dsimp only
  obtain ⟨ε,he,h⟩:=H.other_end_actual_compact_original_linear_first_screens_have_a_uniform_positive_native_spatial_plane b D e₁ e₂ hb hD h₀
  refine ⟨ε,he,?_⟩
  intro w hw y hk hX hY htime
  let q:=H.actualExpBase (b y,D y w)
  let X:=mfderiv 𝓘(ℝ,Q) STModel (fun v:Q => H.actualExpBase (b y,D y v)) w e₁
  let Y:=mfderiv 𝓘(ℝ,Q) STModel (fun v:Q => H.actualExpBase (b y,D y v)) w e₂
  let k':=(H.generatorActualTransportEnd ((b y,D y w),k y)).2
  let T:=H.timeDirection q
  have hd : horizonScreenGramDet (H.g q) X Y≠0 := by
    have hg:= (h w hw y).1
    change (1:ℝ)/2<horizonScreenGramDet (H.g q) X Y at hg
    exact (lt_trans (by norm_num : (0:ℝ)<1/2) hg).ne'
  have hN:=H.original_horizon_physical_transverse_slots q k' X Y T hk hX hY htime.ne hd htime
  have hUnique:=other_end_actual_the_four_true_null_and_nonorthogonal_screen_slots_fix_the_transverse_vector_uniquely
    (H.g q) k' X Y T (actualMetric_symmetry H.g H.lorentz q) hk hX hY htime.ne hd
  refine ⟨hN.1,hN.2.1,hN.2.2.1,hN.2.2.2.1,hN.2.2.2.2,hUnique.2,?_⟩
  intro W hW
  have hAlt:=H.original_horizon_physical_transverse_slots q k' X Y W hk hX hY hW hd htime
  exact hUnique.2 _ hAlt.1 hAlt.2.1 hAlt.2.2.1 hAlt.2.2.2.1

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_same_compact_physical_first_gram_gives_the_unique_past_normal_of_its_actual_radial_phase
