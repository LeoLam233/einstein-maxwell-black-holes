import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_SELECTED_AFFINE_SLICE_GRAPH_HAS_ONE_UNIFORM_LOWER_HEIGHT_SLOPE_FROM_THE_FULL_TWO_SIDED_PHYSICAL_TUBE_METRIC_AND_SPACELIKENESS_OF_THE_VERY_SAME_OLD_CUT_R8
import TOD6_OTHER_END_ACTUAL_THE_SAME_ACTUAL_EUCLIDEAN_TERMINAL_TUBE_HAS_ITS_INJECTIVE_C2_CENTRAL_CHART_AND_ALL_THE_TRUE_INFINITY_BRANCH_SLOTS_WITH_THE_UPPER_BOUND_ON_THE_WHOLE_EUCLIDEAN_SCREEN_R6
import TOD6_OTHER_END_ACTUAL_ONE_ARBITRARILY_SMALL_EUCLIDEAN_TERMINAL_TUBE_HAS_THE_TRUE_SELECTED_CUT_START_SIGNED_DOC_HALF_FORBIDDEN_CENTRE_AND_WHOLE_UPPER_ANNULUS_SIMULTANEOUSLY_FOR_EVERY_MARK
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

theorem ClassificationInput.actual_original_selected_ordinary_infinite_affine_generator_is_impossible_from_its_own_topological_boundary_full_metric_and_genuine_spacelike_cut
    (H:ClassificationInput (M:=M) (S:=S)) (x:H.cutInExterior) {P:Type*} (γ:P→ℝ→M) (L W:(q:M)→TVec q)
    (E:P→Fin 2→ℝ→SpaceTimeModel) (σ:P→ℝ→P) (f:P→ℝ) (z:P)
    (hM:H.OwnsAllActualEuclideanInfiniteTubeSlots γ L W E σ f)
    (hB:H.OwnsEuclideanSelectedInfiniteBoundary x γ L W E)
    (hκ:ContDiff ℝ 1 (fun s:ℝ=>f (σ z s)))
    (hClock:∀ T:ℝ,∃ s:ℝ,0≤s ∧ T<horizonGeneratorAffineClock (fun t:ℝ=>f (σ z t)) s):False:=by
  classical
  let κ:=fun t:ℝ=>f (σ z t)
  let Ψ:=H.originalOrdinaryEuclideanTerminalMap (γ z) L W (E z)
  obtain ⟨δ,C,hδ,hC,hData⟩:=hM
  obtain ⟨rb,_,rr,hrr,rbδ,rrδ,hroom⟩:=hB δ hδ
  obtain ⟨hΨ,hIn,hAnn,hNo,q₀,hq₀⟩:=hroom z
  let A:=H.originalInfiniteAffineSlice x κ Ψ rb rr
  have geom(q:(ℝ×HorizonPhysicalScreen)×ℝ)(hq:q∈A):
      Nonempty (HorizonActualSliceHeightGerm A q) ∧ ∀ T:HorizonActualSliceHeightGerm A q,∀ e:HorizonPhysicalScreen,‖e‖=1 →
      -(3*C+2)*q.2^2≤(horizonGraphHeightVector e T.h q).2:=by
    obtain ⟨w,hw,rfl⟩:=hq
    exact H.the_original_selected_infinite_affine_slice_gets_its_height_germ_and_uniform_lower_slope_from_its_actual_terminal_tube_columns
      x κ hκ Ψ rb rr C hC w ⟨hw.1,hw.2.1,hw.2.2.1⟩ hw.2.2.2
      (hData z w ⟨hw.1.trans_le rbδ,hw.2.1,hw.2.2.1.trans_le rrδ⟩)
  apply H.original_actual_infinite_affine_tube_impossible x κ hκ.continuous Ψ rb rr (3*C+2) hrr (by linarith) hΨ
    (fun T=>by obtain ⟨s,_,hs⟩:=hClock T;exact ⟨s,hs.le⟩) hIn hAnn hNo q₀ hq₀
    (fun q hq=>Classical.choice (geom q hq).1)
  exact fun q hq=>(geom q hq).2
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_original_selected_ordinary_infinite_affine_generator_is_impossible_from_its_own_topological_boundary_full_metric_and_genuine_spacelike_cut
