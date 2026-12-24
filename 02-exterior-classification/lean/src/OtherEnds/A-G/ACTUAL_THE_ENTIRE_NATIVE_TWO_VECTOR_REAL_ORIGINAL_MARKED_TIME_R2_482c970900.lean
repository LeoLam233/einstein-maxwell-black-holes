import TOD6_OTHER_END_ACTUAL_THE_TRUE_METRIC_ON_ANY_GENUINE_TWO_COMPONENT_SCREEN_DISPLACEMENT_IS_ITS_LITERAL_TWO_BY_TWO_GRAM_QUADRATIC_WITH_THE_CORRECT_MIXED_FACTOR_TWO_R2
import TOD6_OTHER_END_ACTUAL_THE_GENUINE_ZERO_HEIGHT_MIXED_TIME_SCREEN_SLOT_VANISHES_EVERYWHERE_ON_THE_SAME_REAL_HORIZON_DISK_AND_HAS_LINEAR_HEIGHT_PRICE_IN_THE_INTRINSIC_PULLBACK_METRIC_R6
import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_NATIVE_SPATIAL_METRIC_BLOCK_ON_ONE_FINITE_WIDTH_REAL_TUBE_HAS_A_UNIFORM_POSITIVE_LOWER_AND_UPPER_QUADRATIC_PRICE_IN_BOTH_GENUINE_SCREEN_DISPLACEMENTS_R6
import TOD6_OTHER_END_ACTUAL_ALL_INTRINSIC_COMPONENTS_OF_THE_GENUINE_TUBE_METRIC_AT_ANY_REAL_ORIGINAL_TIME_ARE_SIMULTANEOUSLY_THE_SAME_RESTARTED_ZERO_TIME_COMPONENTS_ON_ONE_COMMON_THREE_PARAMETER_WIDTH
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

def ClassificationInput.OwnsOriginalAllTimeScreenAndMixedPrices {P:Type*}
    (H:ClassificationInput (M:=M) (S:=S)) (γ:P→ℝ→M) (L W:(p:M)→TVec p) (E:P→Fin 2→ℝ→SpaceTimeModel):Prop:=
  ∃ R C:ℝ,0<R ∧ 0≤C ∧ ∀ z:P,∀ s:ℝ,∀ a:ℝ×ℝ,‖a‖≤R → ∀ r∈Icc (0:ℝ) R,∀ v:ℝ×ℝ,
    let Ψ:=H.originalMarkedOrbitTube (γ z) L W (E z)
    let x:OriginalGeneratorTubeParameters:=(r,(a,s))
    let U:OriginalGeneratorTubeParameters:=(0,(0,1))
    let V:OriginalGeneratorTubeParameters:=(0,(v,0))
    let G:=H.originalIntrinsicTwoSlot Ψ x
    |G U V|≤C*(r*‖v‖) ∧ (v.1^2+v.2^2)/2≤G V V ∧ G V V≤2*(v.1^2+v.2^2)

theorem ClassificationInput.other_end_actual_native_original_screen_metric_and_time_screen_cross_slot_have_uniform_full_vector_prices_at_every_real_orbit_time
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} [TopologicalSpace P] [CompactSpace P] [Nonempty P]
    (γ:P→ℝ→M) (hγ:∀ z:P,Continuous (γ z)) (hb:Continuous (fun z:P=>γ z 0)) (L W:(b:M)→TVec b)
    (E:P→Fin 2→ℝ→SpaceTimeModel) (σ:P→ℝ→P)
    (hR:∀ z:P,∀ s:ℝ,γ z s=γ (σ z s) 0 ∧ ∀ i:Fin 2,E z i s=E (σ z s) i 0)
    (hW:∀ j:M,∀ t∈(extChartAt STModel j).target,ContDiffAt ℝ ∞ (writtenTime W j) t)
    (hSc:∀ z:P,let b:=γ z 0;LightScreen (H.g b) (L b) (E z 0 0) (E z 1 0))
    (hPair:∀ z:P,let b:=γ z 0;H.g b (L b) (W b)≠0)
    (hSt:∀ z:P,ContinuousAt (fun y:P=>writtenOriginalMarkedFrame (γ y) L (E y) (γ z 0) 0) z)
    (hDyn:∀ z:P,∀ j:M,∀ s:ℝ,γ z s∈(extChartAt STModel j).source →
      let Z:=writtenOriginalMarkedFrame (γ z) L (E z) j
      let G:=originalMarkedFrameField (coordTensor H.g j) (horizonFrameWrittenCovector (fun q:M => -(H.g q (W q))) j)
      HasDerivAt Z (G (Z s)) s ∧ ContDiffAt ℝ ∞ G (Z s))
    (hAt:H.OwnsActualAllTimeOriginalTubeAtlas γ L W E) (hCl:H.OwnsOriginalPositiveClockThroughoutEveryRealTubeTime γ L E)
    (hN:H.OwnsTrueOriginalTransverseAtAllMarkedTimes γ L W E):H.OwnsOriginalAllTimeScreenAndMixedPrices γ L W E:=by
  obtain ⟨R₁,C₁,h₁,hC₁,hx⟩:=H.other_end_actual_the_native_mixed_time_screen_metric_has_zero_value_on_the_displaced_horizon_and_linear_radial_price_on_a_common_closed_disk
    (1,0) γ hγ hb L W E hW hSc hPair hSt hDyn hAt hCl hN
  obtain ⟨R₂,C₂,h₂,hC₂,hy⟩:=H.other_end_actual_the_native_mixed_time_screen_metric_has_zero_value_on_the_displaced_horizon_and_linear_radial_price_on_a_common_closed_disk
    (0,1) γ hγ hb L W E hW hSc hPair hSt hDyn hAt hCl hN
  obtain ⟨d,hd,hQ⟩:=H.other_end_actual_uniform_coercivity_of_the_original_spatial_metric_entries_on_a_true_compact_tube_from_the_same_orthonormal_axis
    γ hγ hb L W E hW hSc hPair hSt hDyn hAt
  obtain ⟨η,hη,hReg⟩:=H.other_end_actual_all_intrinsic_metric_pairs_of_the_physical_tube_at_every_real_time_equal_the_exact_same_restarted_mark_on_one_width
    γ hγ L W E σ hR hDyn hAt
  let μ:=min (min R₁ R₂) (min d η)
  have hm:0<μ:=lt_min (lt_min h₁ h₂) (lt_min hd hη)
  let R:=μ/2
  have hRμ:R<μ:=half_lt_self hm
  have hR₁:R<R₁:=hRμ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hR₂:R<R₂:=hRμ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  refine ⟨R,C₁+C₂,half_pos hm,add_nonneg hC₁ hC₂,?_⟩
  intro z s a ha r hr v
  let y:=σ z s
  let F:=H.originalMarkedOrbitTube (γ y) L W (E y)
  let q:OriginalGeneratorTubeParameters:=(r,(a,0))
  let A:OriginalGeneratorTubeParameters→L[ℝ]SpaceTimeModel:=mfderiv 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel F q
  let J:=A.comp originalNativeScreenInsertion
  let g:SpaceTimeModel→L[ℝ]SpaceTimeModel→L[ℝ]ℝ:=H.g (F q)
  let U:OriginalGeneratorTubeParameters:=(0,(0,1))
  let V:OriginalGeneratorTubeParameters:=(0,(v,0))
  let f:(ℝ×ℝ)→L[ℝ]ℝ:=(g (A U)).comp J
  have hX:|f (1,0)|≤C₁*r:=(hx y a (ha.trans hR₁.le)).2 r ⟨hr.1,hr.2.trans hR₁.le⟩
  have hY:|f (0,1)|≤C₂*r:=(hy y a (ha.trans hR₂.le)).2 r ⟨hr.1,hr.2.trans hR₂.le⟩
  have hMX:=actual_original_linear_screen_scalar_with_two_genuine_height_prices_has_one_operator_bound_for_every_screen_direction f r C₁ C₂ hX hY v
  have hw:‖(r,a)‖<μ:=by rw [Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg hr.1];exact max_lt (hr.2.trans_lt hRμ) (ha.trans_lt hRμ)
  have hG:=hQ (r,a) (hw.trans_le ((min_le_right _ _).trans (min_le_left _ _))) y v.1 v.2
  have hEq:=actual_original_spatial_pullback_gram_quadratic_is_the_true_metric_on_each_entire_two_component_screen_displacement g (actualMetric_symmetry H.g H.lorentz (F q)) J v
  have hP:((v.1^2+v.2^2)/2≤g (J v) (J v) ∧ g (J v) (J v)≤2*(v.1^2+v.2^2)):=by rw [hEq];exact hG
  have he:=hReg z s (r,a) (hw.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  change |H.originalIntrinsicTwoSlot _ _ U V|≤_ ∧ _≤H.originalIntrinsicTwoSlot _ _ V V ∧ H.originalIntrinsicTwoSlot _ _ V V≤_
  rw [he U V,he V V]
  exact ⟨hMX,hP⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_native_original_screen_metric_and_time_screen_cross_slot_have_uniform_full_vector_prices_at_every_real_orbit_time
