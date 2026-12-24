import TOD6_OTHER_END_ACTUAL_BOTH_SPACELIKE_COLUMNS_AND_THE_LONGITUDINAL_COLUMN_OF_THE_ACTUAL_SECOND_EXPONENTIAL_AT_ZERO_HEIGHT_ARE_THE_MANIFOLD_DERIVATIVES_OF_THE_VERY_SAME_DISPLACED_FIRST_DISK_R5
import TOD6_OTHER_END_ACTUAL_ON_THE_WHOLE_COMMON_CLOSED_SCREEN_AND_HEIGHT_INTERVAL_EACH_TRUE_PAIR_OF_FIXED_PHYSICAL_TUBE_COLUMNS_HAS_LINEAR_RADIAL_VARIATION_RELATIVE_TO_THE_SAME_TWO_COLUMNS_ON_THE_HORIZON
import TOD6_OTHER_END_ACTUAL_THE_RAW_ORDINARY_UNIT_NULL_FLOW_AND_ITS_OWN_BOUNDED_AFFINE_PRIMITIVE_JOINTLY_PAY_ONE_GENUINE_FINITE_CHART_RADIUS_FOR_THE_COVARIANT_TIME_RATE_ON_EVERY_ENTIRE_FIRST_RADIAL_FLIGHT_R5
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 7500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.other_end_actual_the_native_mixed_time_screen_metric_has_zero_value_on_the_displaced_horizon_and_linear_radial_price_on_a_common_closed_disk
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} [TopologicalSpace P] [CompactSpace P] [Nonempty P]
    (v:ℝ×ℝ) (γ:P→ℝ→M) (hγ:∀ x,Continuous (γ x)) (hb:Continuous (fun x:P => γ x 0))
    (L W:(p:M)→TVec p) (E:P→Fin 2→ℝ→SpaceTimeModel)
    (hW:∀ j:M,∀ u∈(extChartAt STModel j).target,ContDiffAt ℝ ∞ (writtenTime W j) u)
    (hSc:∀ x:P,let p:=γ x 0;LightScreen (H.g p) (L p) (E x 0 0) (E x 1 0))
    (hPair:∀ x:P,let p:=γ x 0;H.g p (L p) (W p)≠0)
    (hState:∀ x:P,ContinuousAt (fun y:P => writtenOriginalMarkedFrame (γ y) L (E y) (γ x 0) 0) x)
    (hDyn:∀ x:P,∀ j:M,∀ t:ℝ,γ x t∈(extChartAt STModel j).source →
      let Z:=writtenOriginalMarkedFrame (γ x) L (E x) j
      let G:=originalMarkedFrameField (coordTensor H.g j) (horizonFrameWrittenCovector (fun q:M => -(H.g q (W q))) j)
      HasDerivAt Z (G (Z t)) t ∧ ContDiffAt ℝ ∞ G (Z t))
    (hA:H.OwnsActualAllTimeOriginalTubeAtlas γ L W E)
    (hC:H.OwnsOriginalPositiveClockThroughoutEveryRealTubeTime γ L E)
    (hN:H.OwnsTrueOriginalTransverseAtAllMarkedTimes γ L W E):
    ∃ R C:ℝ,0<R ∧ 0≤C ∧ ∀ y:P,∀ a:ℝ×ℝ,‖a‖≤R →
      let Ψ:=H.originalMarkedOrbitTube (γ y) L W (E y)
      let G:=fun r:ℝ => H.g (Ψ (r,(a,0))) (mfderiv 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel Ψ (r,(a,0)) (0,(0,1))) (mfderiv 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel Ψ (r,(a,0)) (0,(v,0)))
      G 0=0 ∧ ∀ r∈Icc (0:ℝ) R,|G r|≤C*r := by
  obtain ⟨I,δ,_,_,hδ,_,_,hAt⟩:=hA
  obtain ⟨μ,hμ,hCl⟩:=hC
  obtain ⟨ν,hν,hT⟩:=hN
  obtain ⟨η,C,hη,hC',hL⟩:=H.other_end_actual_two_fixed_physical_tube_columns_pay_a_uniform_linear_height_variation_for_their_intrinsic_metric_on_a_whole_closed_screen_disk (0,(0,1)) (0,(v,0)) γ hγ hb L W E hW hSc hPair hState hDyn
  let m:=min (min δ μ) (min ν η)
  let R:=m/2
  have hm:0<m:=lt_min (lt_min hδ hμ) (lt_min hν hη)
  have hR:0<R:=half_pos hm
  have hl:R<m:=half_lt_self hm
  have lδ:R<δ:=(hl.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
  have lμ:R<μ:=(hl.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
  have lν:R<ν:=(hl.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have lη:R<η:=(hl.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  refine ⟨R,C,hR,hC',?_⟩
  intro y a ha
  dsimp only
  let Ψ:=H.originalMarkedOrbitTube (γ y) L W (E y)
  let x:OriginalGeneratorTubeParameters:=(0,(a,0))
  let B:=H.originalMarkedOrbitDisk (γ y) (E y) a
  let k:=H.originalMarkedOrbitRadial (γ y) L (E y) (a,0)
  let X:=mfderiv 𝓘(ℝ,ℝ×ℝ) STModel (fun b:ℝ×ℝ => H.originalMarkedOrbitDisk (γ y) (E y) b 0) a
  let G:=fun r:ℝ => H.g (Ψ (r,(a,0))) (mfderiv 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel Ψ (r,(a,0)) (0,(0,1))) (mfderiv 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel Ψ (r,(a,0)) (0,(v,0)))
  have hδ':‖((0:ℝ),a)‖<δ:=by rw [Prod.norm_def,norm_zero];exact max_lt hδ (ha.trans_lt lδ)
  obtain ⟨i,_,hChart,_⟩:=hAt (0,a) hδ' y 0
  have hM:MDifferentiableAt 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel Ψ x:=(H.other_end_actual_written_metric_of_any_two_tube_columns_is_the_intrinsic_same_spacetime_metric_on_the_genuine_manifold_derivatives
    (γ i 0) Ψ x (0,(0,1)) (0,(v,0)) hChart.1 (hChart.2.differentiableAt (by norm_num))).1
  obtain ⟨hx,hSp,ht⟩:=H.other_end_actual_on_the_whole_zero_height_screen_the_true_two_stage_map_owns_exactly_the_spatial_and_temporal_columns_of_its_own_first_disk
    (γ y) L W (E y) a 0 hM
  obtain ⟨_,_,_,_,hJ⟩:=hCl a (ha.trans_lt lμ) y 0
  have hZero:H.g (B 0) k (X v)=0:=(hT a (ha.trans_lt lν) y 0).2.2.1 v
  let A:OriginalGeneratorTubeParameters→L[ℝ]SpaceTimeModel:=mfderiv 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel Ψ x
  let Q:SpaceTimeModel→L[ℝ]SpaceTimeModel→L[ℝ]ℝ:=H.g (B 0)
  let α:=H.g (B 0) (H.timeDirection (B 0)) (velocity B 0)/H.g (B 0) (H.timeDirection (B 0)) k
  have hU:(show SpaceTimeModel from A (0,(0,1)))=α • k:=ht.trans hJ
  have hV:(show SpaceTimeModel from A (0,(v,0)))=X v:=hSp v
  have hG:G 0=0:=calc
    _=Q (A (0,(0,1))) (A (0,(v,0))):=congrArg (fun b:M=>H.g b (A (0,(0,1))) (A (0,(v,0)))) hx
    _=Q (α • k) (X v):=congrArg₂ (fun u y:SpaceTimeModel=>Q u y) hU hV
    _=α * Q k (X v):=by rw [Q.map_smul α k];rfl
    _=0:=by rw [show Q k (X v)=0 from hZero,mul_zero]
  refine ⟨hG,?_⟩
  intro r hr
  have hE:|G r-G 0|≤C*r:=hL y a (ha.trans lη.le) r ⟨hr.1,hr.2.trans lη.le⟩
  simpa only [hG,sub_zero] using hE
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_the_native_mixed_time_screen_metric_has_zero_value_on_the_displaced_horizon_and_linear_radial_price_on_a_common_closed_disk
