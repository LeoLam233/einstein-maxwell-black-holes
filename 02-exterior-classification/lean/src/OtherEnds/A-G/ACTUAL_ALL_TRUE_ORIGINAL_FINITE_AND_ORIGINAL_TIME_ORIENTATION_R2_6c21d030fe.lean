import TOD6_OTHER_END_ACTUAL_THE_ENTIRE_NATIVE_TWO_VECTOR_SCREEN_IS_UNIFORMLY_SPACELIKE_AND_ITS_MIXED_TIME_PAIRING_IS_LINEAR_IN_HEIGHT_AND_SCREEN_NORM_AT_EVERY_REAL_ORIGINAL_MARKED_TIME_R2
import TOD6_OTHER_END_ACTUAL_THE_PAST_SIGN_OF_THE_GENUINE_NULL_RADIAL_HEIGHT_COLUMN_HOLDS_AT_ALL_POSITIVE_HEIGHTS_OF_ONE_SHARED_DISK_AT_EVERY_REAL_GENERATOR_TIME_IN_THE_ORIGINAL_TIME_ORIENTATION
import TOD6_OTHER_END_ACTUAL_ON_ONE_WIDTH_AT_EVERY_REAL_TIME_EACH_NATIVE_RADIAL_CROSS_SLOT_IS_EXACTLY_THE_ONE_AT_ZERO_HEIGHT_OF_ITS_VERY_OWN_DISPLACED_FIRST_DISK_R2
import TOD6_OTHER_END_ACTUAL_AT_ZERO_HEIGHT_ON_EVERY_DISPLACED_FIRST_DISK_THE_INTRINSIC_RADIAL_TIME_PAIRING_IS_THE_ORIGINAL_POSITIVE_CLOCK_AND_EVERY_RADIAL_SCREEN_PAIRING_VANISHES_IN_THE_SAME_TUBE_R3
import TOD6_OTHER_END_ACTUAL_THE_PHYSICAL_AFFINE_CANCELLATION_ESTIMATE_FOR_THE_ORIGINAL_GENERATOR_METRIC_IS_UNIFORM_OVER_EVERY_REAL_ORBIT_TIME_USING_ITS_OWN_DISPLACED_CLOCK_RETURNED_FRAME_AND_IDENTICAL_RADIAL_TUBE_R6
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

def ClassificationInput.OwnsEntireIntrinsicOrdinaryAffineTubeMetric {P:Type*}
    (H:ClassificationInput (M:=M) (S:=S)) (γ:P→ℝ→M) (L W:(q:M)→TVec q)
    (E:P→Fin 2→ℝ→SpaceTimeModel) (σ:P→ℝ→P) (f:P→ℝ):Prop:=
  ∃ R C:ℝ,0<R ∧ 0≤C ∧ ∀ z:P,∀ s:ℝ,∀ a:ℝ×ℝ,‖a‖≤R → ∀ r∈Icc (0:ℝ) R,
    let F:=H.originalMarkedOrbitDisk (γ z) (E z) a
    let K:=H.originalMarkedOrbitRadial (γ z) L (E z) (a,s)
    let α:=H.g (F s) (H.timeDirection (F s)) (velocity F s)/H.g (F s) (H.timeDirection (F s)) K
    let Ψ:=H.originalMarkedOrbitTube (γ z) L W (E z)
    let x:OriginalGeneratorTubeParameters:=(r,(a,s))
    let S₁:OriginalGeneratorTubeParameters:=(0,(0,1))
    let N:OriginalGeneratorTubeParameters:=(1,(0,0))
    let W₁:=fun u:ℝ×ℝ => ((0,(u,0)):OriginalGeneratorTubeParameters)
    let g:=H.originalIntrinsicTwoSlot Ψ x
    1/2<α ∧ α<2 ∧ g N N=0 ∧ g N S₁=α ∧ (∀ u:ℝ×ℝ,g N (W₁ u)=0) ∧
      0<H.g (Ψ x) (mfderiv 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel Ψ x N) (H.timeDirection (Ψ x)) ∧
      |g S₁ S₁+2*α*f (σ z s)*r|≤C*r^2 ∧ (∀ u:ℝ×ℝ,|g S₁ (W₁ u)|≤C*(r*‖u‖)) ∧
      ∀ u:ℝ×ℝ,(u.1^2+u.2^2)/2≤g (W₁ u) (W₁ u) ∧ g (W₁ u) (W₁ u)≤2*(u.1^2+u.2^2)

theorem ClassificationInput.other_end_actual_same_tube_owns_every_intrinsic_C30R_terminal_metric_slot_on_one_true_uniform_screen_and_positive_height_at_every_original_time
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} (γ:P→ℝ→M) (L W:(q:M)→TVec q)
    (E:P→Fin 2→ℝ→SpaceTimeModel) (σ:P→ℝ→P) (f:P→ℝ)
    (hN:H.OwnsIntrinsicOpenRadialNullGerms γ L W E) (hX:H.OwnsAllTimeRadialCrossConstancy γ L W E)
    (h0:H.OwnsActualAllTimeZeroHeightRadialPairings γ L W E) (hP:H.OwnsTrueAllTimePastRadialSide γ L W E)
    (hQ:H.OwnsOriginalAllTimeAffineMetricCancellation γ L W E σ f) (hS:H.OwnsOriginalAllTimeScreenAndMixedPrices γ L W E):
    H.OwnsEntireIntrinsicOrdinaryAffineTubeMetric γ L W E σ f:=by
  obtain ⟨δN,hδN,pN⟩:=hN
  obtain ⟨δX,hδX,pX⟩:=hX
  obtain ⟨δ0,hδ0,p0⟩:=h0
  obtain ⟨δP,hδP,pP⟩:=hP
  obtain ⟨δQ,CQ,hδQ,hCQ,pQ⟩:=hQ
  obtain ⟨δS,CS,hδS,_,pS⟩:=hS
  let μ:=min (min δN δX) (min (min δ0 δP) (min δQ δS))
  have hm:0<μ:=lt_min (lt_min hδN hδX) (lt_min (lt_min hδ0 hδP) (lt_min hδQ hδS))
  let R:=μ/2
  have hm':R<μ:=half_lt_self hm
  have mN:R<δN:=hm'.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have mX:R<δX:=hm'.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have m0:R<δ0:=hm'.trans_le (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have mP:R<δP:=hm'.trans_le (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have mQ:R<δQ:=hm'.trans_le (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have mS:R<δS:=hm'.trans_le (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  let C:=max CQ CS
  refine ⟨R,C,half_pos hm,hCQ.trans (le_max_left _ _),?_⟩
  intro z s a ha r hr
  let Ψ:=H.originalMarkedOrbitTube (γ z) L W (E z)
  let x:OriginalGeneratorTubeParameters:=(r,(a,s))
  let x₀:OriginalGeneratorTubeParameters:=(0,(a,s))
  let N:OriginalGeneratorTubeParameters:=(1,(0,0))
  let U:OriginalGeneratorTubeParameters:=(0,(0,1))
  let V:=fun u:ℝ×ℝ => ((0,(u,0)):OriginalGeneratorTubeParameters)
  have hw:‖(r,a)‖≤R:=by rw [Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg hr.1];exact max_le hr.2 ha
  have symm(u v:OriginalGeneratorTubeParameters):H.originalIntrinsicTwoSlot Ψ x u v=H.originalIntrinsicTwoSlot Ψ x v u:=
    (actualMetric_symmetry H.g H.lorentz (Ψ x)) _ _
  obtain ⟨hl,hh,hu,hv,_⟩:=p0 a (ha.trans_lt m0) z s
  have no:H.originalIntrinsicTwoSlot Ψ x N N=0:=(pN z x (hw.trans_lt mN)).self_of_nhds
  have cross:=pX (r,a) (hw.trans_lt mX) z s
  have past:=pP z s r hr.1 a (hw.trans_lt mP)
  have price:=(pQ z s a (ha.trans mQ.le)).2.2 r ⟨hr.1,hr.2.trans mQ.le⟩
  have scr:=pS z s a (ha.trans mS.le) r ⟨hr.1,hr.2.trans mS.le⟩
  refine ⟨hl,hh,no,(symm N U).trans ((cross U).trans hu),fun u=>(symm N (V u)).trans ((cross (V u)).trans (hv u)),past,?_,?_,fun u=>(scr u).2⟩
  · exact price.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · intro u
    exact (scr u).1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hr.1 (norm_nonneg _)))
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_same_tube_owns_every_intrinsic_C30R_terminal_metric_slot_on_one_true_uniform_screen_and_positive_height_at_every_original_time
