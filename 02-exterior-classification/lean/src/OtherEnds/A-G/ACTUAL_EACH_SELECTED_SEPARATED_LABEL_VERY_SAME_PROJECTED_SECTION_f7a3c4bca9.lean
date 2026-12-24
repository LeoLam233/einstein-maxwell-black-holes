import TOD6_OTHER_END_ACTUAL_EACH_ORIGINAL_MARKED_AXIS_WITH_A_SELECTED_LAMBDA_LABEL_HAS_TRUE_SELECTEDSIDE_OLD_CUT_STARTS_AT_POSITIVE_HEIGHT_IN_EVERY_REAL_SCREEN_AND_HEIGHT_WINDOW_OF_ITS_OWN_GENUINE_TUBE
import TOD6_OTHER_END_ACTUAL_THE_CLOSED_FINITE_CHART_BUFFERS_OF_THE_ORIGINAL_TUBE_AND_A_UNIFORM_TRUE_JACOBIAN_LOWER_PRICE_PERSIST_IN_ITS_ACTUAL_EUCLIDEAN_TERMINAL_SCREEN_AT_ALL_TIMES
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

theorem ClassificationInput.other_end_actual_each_selected_original_label_at_a_true_axis_furnishes_a_true_positive_start_even_in_any_euclidean_terminal_screen_window
    (H:ClassificationInput (M:=M) (S:=S)) (x₀:H.cutInExterior) {P:Type*} (γ:P→ℝ→M) (L W:(p:M)→TVec p) (E:P→Fin 2→ℝ→SpaceTimeModel)
    (hA:H.OwnsActualAllTimeOriginalTubeAtlas γ L W E) (hD:H.OwnsOriginalDOCAtPositiveTubeHeightsAtEveryTime γ L W E)
    (z:P) (l:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
    (hl:l∈closure (H.otherEndActualSeparatedOriginalCut x₀.val)) (he:l.point=γ z 0)
    (rb rr:ℝ) (hb:0<rb) (hr:0<rr) (U:Set (OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))) (hU:U∈𝓝 l):
    let Ψ:=H.originalOrdinaryEuclideanTerminalMap (γ z) L W (E z)
    ∃ q:RealAffineTerminalTubeParameters,‖q.2.1‖<rb ∧ 0<q.2.2 ∧ q.2.2<rr ∧ Ψ q∈Subtype.val '' H.actualExteriorSectionComponent x₀ ∧
      ∃ l'∈U∩H.otherEndActualSeparatedOriginalCut x₀.val,l'.point=Ψ q:=by
  let B:=horizonPhysicalScreenPairEquiv
  let c:=‖B.symm.toContinuousLinearMap‖+1
  have hc:0<c:=by dsimp [c]; positivity
  obtain ⟨g,hg,hp,hr',hM,hU'⟩:=H.other_end_actual_every_native_tube_at_an_axis_projecting_to_the_selected_old_cut_has_true_positive_height_selected_section_starts_in_arbitrarily_small_screen_and_height_windows
    x₀ γ L W E hA hD z l hl he (rb/c) rr (div_pos hb hc) hr U hU
  let v:=B.symm g.2.1
  let q:RealAffineTerminalTubeParameters:=(g.2.2,(v,g.1))
  have hv:‖v‖<rb:=calc
    ‖v‖≤‖B.symm.toContinuousLinearMap‖*‖g.2.1‖:=B.symm.toContinuousLinearMap.le_opNorm _
    _≤c*‖g.2.1‖:=mul_le_mul_of_nonneg_right (by dsimp [c];linarith) (norm_nonneg _)
    _<rb:=by simpa only [mul_comm] using (lt_div_iff₀ hc).mp hg
  have hPair:((v 0,v 1):ℝ×ℝ)=g.2.1:=B.apply_symm_apply _
  have hq:originalEuclideanTimeFirstTubeRebase q=g:=by
    change (g.1,((v 0,v 1),g.2.2))=g
    rw [hPair]
  have hF:H.originalOrdinaryEuclideanTerminalMap (γ z) L W (E z) q=H.originalMarkedOrbitTube (γ z) L W (E z) g:=
    congrArg (H.originalMarkedOrbitTube (γ z) L W (E z)) hq
  exact ⟨q,hv,hp,hr',hF.symm ▸ hM,hF.symm ▸ hU'⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_each_selected_original_label_at_a_true_axis_furnishes_a_true_positive_start_even_in_any_euclidean_terminal_screen_window
