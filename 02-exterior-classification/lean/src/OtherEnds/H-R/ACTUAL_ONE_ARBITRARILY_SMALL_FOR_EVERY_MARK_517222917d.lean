import TOD6_OTHER_END_ACTUAL_EACH_SELECTED_SEPARATED_LABEL_AT_AN_ACTUAL_TUBE_AXIS_GIVES_POSITIVE_TRUE_CUT_STARTS_IN_ARBITRARILY_SMALL_EUCLIDEAN_TERMINAL_SCREEN_AND_HEIGHT_WINDOWS_WITH_THE_VERY_SAME_PROJECTED_SECTION
import TOD6_OTHER_END_ACTUAL_THE_SELECTED_REAL_OLD_CUT_HAS_NO_CENTRAL_RETURN_AND_NO_POSITIVE_UPPER_ANNULUS_CONTACT_AT_ANY_ORIGINAL_GENERATOR_TIME_ON_THE_UNCHANGED_SCREEN_AND_HEIGHT_RADII_R3
import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_HILBERT_SCREEN_COORDINATES_FIT_INSIDE_THE_NATIVE_PRODUCT_DISK_AND_THE_INVERSE_REBASE_NORM_TRANSFERS_A_TRUE_JACOBIAN_LOWER_PRICE
import TOD6_OTHER_END_ACTUAL_IN_ANY_GENUINE_ORIGINAL_CHART_ROOM_THE_ACTUAL_PULLBACK_METRIC_ON_TWO_TUBE_COLUMNS_EQUALS_THE_SAME_INTRINSIC_SPACETIME_METRIC_ON_THE_TWO_PHYSICAL_MANIFOLD_DERIVATIVES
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

def ClassificationInput.OwnsEuclideanSelectedInfiniteBoundary {P:Type*}
    (H:ClassificationInput (M:=M) (S:=S)) (x:H.cutInExterior) (γ:P→ℝ→M) (L W:(q:M)→TVec q) (E:P→Fin 2→ℝ→SpaceTimeModel):Prop:=
    ∀ cap>0,∃ rb>0,∃ rr>0,rb≤cap ∧ rr≤cap ∧ ∀ z:P,
      let Ψ:=H.originalOrdinaryEuclideanTerminalMap (γ z) L W (E z)
      let C:=Subtype.val '' H.actualExteriorSectionComponent x
      ContinuousOn Ψ {q | ‖q.2.1‖<rb ∧ 0<q.2.2 ∧ q.2.2<rr} ∧
      (∀ q:RealAffineTerminalTubeParameters,‖q.2.1‖<rb → 0<q.2.2 → q.2.2<rr → Ψ q∈H.outside) ∧
      (∀ q:RealAffineTerminalTubeParameters,‖q.2.1‖<rb → q.2.2∈Icc (rr/2) rr → Ψ q∉C) ∧
      (∀ q:RealAffineTerminalTubeParameters,q.2.1=0 → 0<q.2.2 → q.2.2<rr → Ψ q∉C) ∧
      ∃ q:RealAffineTerminalTubeParameters,‖q.2.1‖<rb ∧ 0<q.2.2 ∧ q.2.2<rr ∧ Ψ q∈C

theorem ClassificationInput.other_end_actual_all_topological_infinite_affine_tube_boundary_data_belong_to_the_same_original_selected_label_and_genuine_euclidean_terminal_tube
    (H:ClassificationInput (M:=M) (S:=S)) (x:H.cutInExterior) {P:Type*} (γ:P→ℝ→M) (L W:(q:M)→TVec q) (E:P→Fin 2→ℝ→SpaceTimeModel)
    (hA:H.OwnsActualAllTimeOriginalTubeAtlas γ L W E) (hD:H.OwnsOriginalDOCAtPositiveTubeHeightsAtEveryTime γ L W E)
    (hE:H.OwnsEuclideanClosedTerminalTubeAtlas γ L W E) (hR:H.OwnsSelectedSectionAllTimeAnnulus x γ L W E)
    (hΛ:∀ z:P,γ z 0∈OriginalExteriorSideGerm.point '' closure (H.otherEndActualSeparatedOriginalCut x.val)):
    H.OwnsEuclideanSelectedInfiniteBoundary x γ L W E:=by
  obtain ⟨R,hR₀,hNo,hAnn⟩:=hR
  obtain ⟨d,hd,η,hη,hDOC⟩:=hD
  obtain ⟨B,hB,I,u,c,hu,hc,hEU⟩:=hE
  intro cap hcap
  let rr:=min cap (min R (min η u))
  have hrr:0<rr:=lt_min hcap (lt_min hR₀ (lt_min hη hu))
  have rrR:rr≤R:=(min_le_right _ _).trans (min_le_left _ _)
  have rrη:rr≤η:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have rru:rr≤u:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨δ,hδ,hTop⟩:=hAnn rr ⟨hrr,rrR⟩
  let rb:=min cap (min δ (min d u))
  have hrb:0<rb:=lt_min hcap (lt_min hδ (lt_min hd hu))
  have rbδ:rb≤δ:=(min_le_right _ _).trans (min_le_left _ _)
  have rbd:rb≤d:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have rbu:rb≤u:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨rb,hrb,rr,hrr,min_le_left _ _,min_le_left _ _,?_⟩
  intro z
  let F:=H.originalOrdinaryEuclideanTerminalMap (γ z) L W (E z)
  have hn(q:RealAffineTerminalTubeParameters):‖((q.2.1 0,q.2.1 1):ℝ×ℝ)‖≤‖q.2.1‖:=original_terminal_hilbert_screen_is_at_least_the_true_native_pair_norm _
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro q hq
    obtain ⟨j,_,_,hSrc,hJ,_⟩:=hEU z q (hq.1.trans_le rbu) (by rw [abs_of_pos hq.2.1];exact hq.2.2.trans_le rru)
    exact (H.other_end_actual_written_metric_of_any_two_tube_columns_is_the_intrinsic_same_spacetime_metric_on_the_genuine_manifold_derivatives
      (γ j 0) F q 0 0 hSrc (hJ.differentiableAt (by norm_num))).1.continuousAt.continuousWithinAt
  · intro q hb hp ht
    exact (hDOC z q.1 (q.2.1 0,q.2.1 1) ((hn q).trans (hb.trans_le rbd).le) q.2.2 (by rw [abs_of_pos hp];exact ht.trans_le rrη)).mpr hp
  · intro q hb ht
    exact (hTop (q.2.1 0,q.2.1 1) ((hn q).trans_lt (hb.trans_le rbδ)) z q.1 q.2.2 ht).2
  · intro q hb hp ht
    have hp':((q.2.1 0,q.2.1 1):ℝ×ℝ)=0:=by rw [hb];rfl
    change H.originalMarkedOrbitTube (γ z) L W (E z) (q.2.2,((q.2.1 0,q.2.1 1),q.1))∉_
    rw [hp']
    exact hNo z q.1 q.2.2 ⟨hp,ht.le.trans rrR⟩
  · obtain ⟨l,hl,he⟩:=hΛ z
    obtain ⟨q,hq,hp,ht,hq',_⟩:=H.other_end_actual_each_selected_original_label_at_a_true_axis_furnishes_a_true_positive_start_even_in_any_euclidean_terminal_screen_window
      x γ L W E hA ⟨d,hd,η,hη,hDOC⟩ z l hl he rb rr hrb hrr univ univ_mem
    exact ⟨q,hq,hp,ht,hq'⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_all_topological_infinite_affine_tube_boundary_data_belong_to_the_same_original_selected_label_and_genuine_euclidean_terminal_tube
