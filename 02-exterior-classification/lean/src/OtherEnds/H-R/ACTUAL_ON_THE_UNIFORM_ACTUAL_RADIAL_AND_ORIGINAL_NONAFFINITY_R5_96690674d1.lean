import TOD6_OTHER_END_ACTUAL_THE_COMPACT_ORIGINAL_MARKED_ODE_AND_ITS_ACTUAL_RETURN_CURVES_PAY_ONE_POSITIVE_RADIUS_ON_WHICH_EVERY_DISPLACED_PARALLEL_NULL_HAS_ITS_OWN_BASE_NONAFFINITY_IN_ONE_OF_FINITE_TRUE_SPACETIME_CHARTS_R3
import TOD6_OTHER_END_ACTUAL_ON_ONE_AND_THE_SAME_ORIGINAL_ORDINARY_COMPACT_UNIT_FLOW_THE_COMPLETE_TRUE_TUBE_HAS_POSITIVE_CLOCK_CANONICAL_NULL_TRANSVERSE_AND_EXACT_UNIT_SCREEN_PAIRINGS_AT_EVERY_REAL_TIME_R4
import TOD6_OTHER_END_ACTUAL_A_REAL_COVARIANT_RATE_ON_ONE_ENTIRE_DISPLACED_FIRST_RADIAL_FLIGHT_IN_ANY_TRUE_GRAPH_CHART_GIVES_THE_ORDINARY_TIME_JETS_OF_ITS_ACTUAL_ENDPOINT_AND_PARALLEL_NULL
import TOD6_OTHER_END_ACTUAL_IN_ANY_SELECTED_ORIGINAL_SPACETIME_CHART_THE_ACTUAL_ZERO_HEIGHT_TUBE_LONGITUDINAL_METRIC_DERIVATIVE_IS_MINUS_TWICE_THE_SAME_RADICAL_CLOCK_AND_TRUE_DISK_KAPPA
import TOD6_OTHER_END_ACTUAL_THE_LITERAL_INTRINSIC_SPACETIME_METRIC_ON_A_TRUE_LONGITUDINAL_COLUMN_HAS_THE_WRITTEN_IMMERSION_HEIGHT_DERIVATIVE_IN_EVERY_C2_ORIGINAL_CHART_WITH_THE_ACTUAL_TUBE_SOURCE_GERM_R2
import TOD6_OTHER_END_ACTUAL_A_TRUE_TUBE_THAT_IS_TWICE_DIFFERENTIABLE_IN_ONE_PHYSICAL_CHART_HAS_A_SOURCE_GERM_AND_THE_SAME_TWO_REGULAR_DERIVATIVES_IN_EVERY_OTHER_PHYSICAL_CHART_CONTAINING_THE_EVENT
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 7500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

def ClassificationInput.OwnsIntrinsicOriginalInitialHeightJet
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} (γ:P→ℝ→M) (L W:(q:M)→TVec q) (E:P→Fin 2→ℝ→SpaceTimeModel) (f:P→ℝ):Prop:=
  ∃ δ>0,∀ z:P,∀ a:ℝ×ℝ,‖a‖<δ →
    let B:=H.originalMarkedOrbitDisk (γ z) (E z) a
    let k:=H.originalMarkedOrbitRadial (γ z) L (E z) (a,0)
    let ℓ:=H.g (B 0) (H.timeDirection (B 0))
    let c:=ℓ (velocity B 0)/ℓ k
    let Ψ:=H.originalMarkedOrbitTube (γ z) L W (E z)
    let G:=fun r:ℝ => H.originalPhysicalLongitudinalSlot Ψ (r,(a,0))
    G 0=0 ∧ HasDerivAt G (-2*c*f z) 0

theorem ClassificationInput.other_end_actual_uniform_intrinsic_zero_height_value_and_true_linear_jet_of_the_same_physical_tube_follow_from_its_own_atlas_clock_transverse_and_curvature
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} (γ:P→ℝ→M) (L W:(q:M)→TVec q) (E:P→Fin 2→ℝ→SpaceTimeModel)
    (lam:(q:M)→TVec q→L[ℝ]ℝ) (f:P→ℝ)
    (hR:H.OwnsUniformFiniteChartRadialRate γ L E lam)
    (hF:∀ z:P,∀ p:M,γ z 0∈(extChartAt STModel p).source → H.realOrdinaryKappaRead lam p (γ z 0) (L (γ z 0))=f z)
    (hAt:H.OwnsActualAllTimeOriginalTubeAtlas γ L W E) (hα:H.OwnsOriginalPositiveClockThroughoutEveryRealTubeTime γ L E)
    (hN:H.OwnsTrueOriginalTransverseAtAllMarkedTimes γ L W E):
    H.OwnsIntrinsicOriginalInitialHeightJet γ L W E f:=by
  obtain ⟨I,ρ,hρ,hRad⟩:=hR
  obtain ⟨_,τ,_,_,hτ,_,_,hA⟩:=hAt
  obtain ⟨μ,hμ,hClock⟩:=hα
  obtain ⟨ν,hν,hN'⟩:=hN
  let R:=min (min ρ τ) (min μ ν)
  refine ⟨R,lt_min (lt_min hρ hτ) (lt_min hμ hν),?_⟩
  intro z a ha
  have hρ':‖a‖<ρ:=ha.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hτ':‖a‖<τ:=ha.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hμ':‖a‖<μ:=ha.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hν':‖a‖<ν:=ha.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨x,_,hDisk⟩:=hRad z
  let p:=γ x 0
  let e:=extChartAt STModel p
  let B:=H.originalMarkedOrbitDisk (γ z) (E z) a
  let k:=fun t:ℝ => H.originalMarkedOrbitRadial (γ z) L (E z) (a,t)
  let N:=fun t:ℝ => H.originalMarkedOrbitTransverse (γ z) L W (E z) (a,t)
  let ℓ:=H.g (B 0) (H.timeDirection (B 0))
  let c:=ℓ (velocity B 0)/ℓ (k 0)
  let Ψ:=H.originalMarkedOrbitTube (γ z) L W (E z)
  let q:OriginalGeneratorTubeParameters:=(0,(a,0))
  let n:OriginalGeneratorTubeParameters:=(1,(0,0))
  let d:OriginalGeneratorTubeParameters:=(0,(0,1))
  let G:=fun r:ℝ => H.originalPhysicalLongitudinalSlot Ψ (r,(a,0))
  let κ:=H.realOrdinaryKappaRead lam p (γ z 0) (L (γ z 0))
  have hAt1:=hDisk a hρ' 1 ⟨zero_le_one,le_rfl⟩
  have hJet:=H.other_end_actual_final_physical_first_flight_time_jet_from_a_selected_true_chart_covariant_ray_rate_without_restricting_the_chart_to_its_axis_point
    p (γ z) L (E z) κ a hAt1.1 hAt1.2.1 hAt1.2.2.1 hAt1.2.2.2
  have hp:B 0∈e.source:=hJet.1
  have hBase:γ z 0∈e.source:=by
    have h0:‖(0:ℝ×ℝ)‖<ρ:=by simpa only [norm_zero] using hρ
    have hP: H.actualExpBase (γ z 0,(0:ℝ) • ((0:ℝ) • E z 0 0+(0:ℝ) • E z 1 0))∈e.source:=(hDisk 0 h0 0 ⟨le_refl _,zero_le_one⟩).1
    rw [zero_smul] at hP
    exact (congrArg (fun v:M => v∈e.source) (congrArg Prod.fst (H.actualExpPhase_zero_launch (γ z 0)))).mp hP
  have hκ:κ=f z:=hF z p hBase
  have hw:‖((0:ℝ),a)‖<τ:=by rw [Prod.norm_def,norm_zero];exact max_lt hτ hτ'
  obtain ⟨y,_,hChart,_⟩:=hA (0,a) hw z 0
  have hq0:Ψ q=B 0:=H.original_marked_orbit_tube_at_zero_height_is_always_its_actual_first_exponential_disk (γ z) L W (E z) a 0
  have hsQ:Ψ q∈e.source:=(congrArg (fun q:M => q∈e.source) hq0).mpr hp
  obtain ⟨hQ,hC⟩:=other_end_actual_C2_of_one_genuine_tube_room_is_C2_in_every_other_original_chart_at_that_event
    Ψ q (γ y 0) p hChart.1 hChart.2 hsQ
  have hD:=hClock a hμ' z 0
  have hS:∀ᶠ t:ℝ in 𝓝 0,B t∈e.source:=hD.1.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds hp)
  have hGerm:∀ᶠ t:ℝ in 𝓝 0,B t∈e.source ∧ MDifferentiableAt RModel STModel B t ∧ H.g (B t) (k t) (N t)=1 ∧
      ∃ u:ℝ,mfderiv RModel STModel B t (1:ℝ)=u • k t:=by
    filter_upwards [hS] with t ht
    have h:=hClock a hμ' z t
    exact ⟨ht,h.1,(hN' a hν' z t).2.2.2.1,_,h.2.2.2.2⟩
  have hSlope:immersionDM (coordTensor H.g p) (e ∘ Ψ) q n d d= -2*c*κ:=
    H.other_end_actual_native_zero_height_GSS_slope_is_the_true_minus_two_clock_rate_in_any_genuine_chart_with_the_own_displaced_radial_time_jet
      p (γ z) L W (E z) κ a hJet c hC hD.2.2.2.2 hGerm
  have hDV:HasDerivAt G (immersionDM (coordTensor H.g p) (e ∘ Ψ) q n d d) 0:=
    H.other_end_actual_at_every_true_physical_tube_source_the_intrinsic_longitudinal_scalar_has_height_derivative_exactly_the_written_immersion_metric_jet
      p Ψ a 0 0 hQ hC
  have hr':G 0=immersionMetric (coordTensor H.g p) (e ∘ Ψ) q d d:=
    (H.other_end_actual_written_metric_of_any_two_tube_columns_is_the_intrinsic_same_spacetime_metric_on_the_genuine_manifold_derivatives
      p Ψ q d d hQ (hC.differentiableAt (by norm_num))).2.symm
  have hZ:=hN' a hν' z 0
  have hCol:=H.other_end_actual_displaced_zero_height_tube_columns_give_the_same_physical_clock_multiple_and_unit_cross_pair
    p (γ z) L W (E z) a 0 c hp (hC.differentiableAt (by norm_num)) hD.1 hD.2.2.2.2 hZ.2.2.2.1
  have hV:fderiv ℝ (e ∘ Ψ) q d=c • chartForward p (B 0) (k 0):=hCol.2.1
  have hz:immersionMetric (coordTensor H.g p) (e ∘ Ψ) q d d=0:=by
    change chartB (coordTensor H.g p) (e (Ψ q)) (fderiv ℝ (e ∘ Ψ) q d) (fderiv ℝ (e ∘ Ψ) q d)=0
    rw [hq0,hV]
    let V:SpaceTimeModel:=chartForward p (B 0) (k 0)
    let Q:=chartB (coordTensor H.g p) (e (B 0))
    have hk:Q V V=0:=by
      change chartB (coordTensor H.g p) (e (B 0)) (chartForward p (B 0) (k 0)) (chartForward p (B 0) (k 0))=0
      rw [chartB_read_at_source H.g p (B 0) hp]
      have hv:chartBackward p (B 0) (chartForward p (B 0) (k 0))=k 0:=chartBackward_forward p (B 0) hp (k 0)
      exact (congrArg₂ (fun u v:SpaceTimeModel => H.g (B 0) u v) hv hv).trans hZ.1
    change Q (c • V) (c • V)=0
    rw [Q.map_smul c V]
    change c*(Q V (c • V))=0
    rw [(Q V).map_smul c V,hk]
    simp
  change G 0=0 ∧ HasDerivAt G (-2*c*f z) 0
  exact ⟨hr'.trans hz,(hSlope.trans (congrArg (fun t:ℝ => -2*c*t) hκ)) ▸ hDV⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_uniform_intrinsic_zero_height_value_and_true_linear_jet_of_the_same_physical_tube_follow_from_its_own_atlas_clock_transverse_and_curvature
