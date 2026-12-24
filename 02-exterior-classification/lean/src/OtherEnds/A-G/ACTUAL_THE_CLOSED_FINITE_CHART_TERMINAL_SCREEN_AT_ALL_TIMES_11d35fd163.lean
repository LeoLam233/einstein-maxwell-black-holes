import TOD6_OTHER_END_ACTUAL_ONE_RAW_ORDINARY_COMPACT_PHASE_FAMILY_OWNS_THE_SAME_AFFINE_METRIC_CLOCK_CLOSED_CHART_BUFFERS_CANONICAL_FLIGHTS_RADIAL_NULL_GERMS_AND_TRUE_DOC_BARRIER
import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_HILBERT_SCREEN_COORDINATES_FIT_INSIDE_THE_NATIVE_PRODUCT_DISK_AND_THE_INVERSE_REBASE_NORM_TRANSFERS_A_TRUE_JACOBIAN_LOWER_PRICE
import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_FOUR_COLUMN_UNIT_SPHERE_JACOBIAN_MARGIN_IS_THE_SAME_LOWER_OPERATOR_PRICE_ON_ALL_DISPLACEMENTS_AND_IMPLIES_GENUINE_CHART_INJECTIVITY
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

def ClassificationInput.originalOrdinaryEuclideanTerminalMap
    (H:ClassificationInput (M:=M) (S:=S)) (γ:ℝ→M) (L W:(q:M)→TVec q) (E:Fin 2→ℝ→SpaceTimeModel):RealAffineTerminalTubeParameters→M:=
  H.originalMarkedOrbitTube γ L W E ∘ originalEuclideanTimeFirstTubeRebase

def ClassificationInput.OwnsEuclideanClosedTerminalTubeAtlas {P:Type*}
    (H:ClassificationInput (M:=M) (S:=S)) (γ:P→ℝ→M) (L W:(q:M)→TVec q) (E:P→Fin 2→ℝ→SpaceTimeModel):Prop:=
  ∃ B:P→Set M,(∀ z:P,IsClosed (B z) ∧ B z⊆(extChartAt STModel (γ z 0)).source) ∧
    ∃ I:Finset P,∃ δ d:ℝ,0<δ ∧ 0<d ∧ ∀ z:P,∀ q:RealAffineTerminalTubeParameters,‖q.2.1‖<δ → |q.2.2|<δ → ∃ i∈I,
      let F:=H.originalOrdinaryEuclideanTerminalMap (γ z) L W (E z)
      let e:=extChartAt STModel (γ i 0)
      F q∈B i ∧ (∀ᶠ y in 𝓝 q,F y∈e.source) ∧ ContDiffAt ℝ (1+1) (e ∘ F) q ∧ ∀ v:RealAffineTerminalTubeParameters,d*‖v‖≤‖fderiv ℝ (e ∘ F) q v‖

theorem ClassificationInput.other_end_actual_same_closed_physical_buffers_and_a_uniform_lower_jacobian_margin_transfer_to_all_real_euclidean_terminal_times_and_screen_directions
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} (γ:P→ℝ→M) (L W:(q:M)→TVec q)
    (E:P→Fin 2→ℝ→SpaceTimeModel) (h:H.OwnsOriginalClosedFiniteTubeAtlas γ L W E):
    H.OwnsEuclideanClosedTerminalTubeAtlas γ L W E:=by
  obtain ⟨B,hB,I,δ,c,C,hδ,hc,_,hAt⟩:=h
  let A:=originalEuclideanTimeFirstTubeRebase
  let K:=‖A.symm.toContinuousLinearMap‖+1
  have hK:0<K:=by positivity
  refine ⟨B,hB,I,δ,c/K,hδ,div_pos hc hK,?_⟩
  intro z q hβ hr
  let w:ℝ×(ℝ×ℝ):=(q.2.2,(q.2.1 0,q.2.1 1))
  have hw:‖w‖<δ:=by
    change max ‖q.2.2‖ ‖((q.2.1 0,q.2.1 1):ℝ×ℝ)‖<δ
    exact max_lt (by simpa only [Real.norm_eq_abs] using hr) ((original_terminal_hilbert_screen_is_at_least_the_true_native_pair_norm q.2.1).trans_lt hβ)
  obtain ⟨i,hi,⟨hOut,hS,hD⟩,hJ⟩:=hAt w hw z q.1
  let F:=H.originalMarkedOrbitTube (γ z) L W (E z)
  let e:=extChartAt STModel (γ i 0)
  let J:=fderiv ℝ (e ∘ F) (A q)
  have hC:ContDiffAt ℝ (1+1) (e ∘ F) (A q):=hD
  have hlow:∀ v:OriginalGeneratorTubeParameters,c*‖v‖≤‖J v‖:=(actual_original_signed_unit_column_margin_is_the_same_lower_operator_price_on_every_tangent_displacement J c hc (fun v hv=>(hJ v hv).1)).1
  have heq:=actual_true_written_Euclidean_terminal_jet_is_the_same_original_physical_tube_jet_after_the_two_registered_parameter_changes F e q (hC.differentiableAt (by norm_num))
  have hJ':=actual_inverse_norm_of_the_terminal_parameter_rebase_transfers_an_original_lower_jacobian_price_to_every_terminal_direction_without_preserving_the_two_screen_norms A J c hc hlow
  refine ⟨i,hi,hOut,(A.continuous.continuousAt (x:=q)).tendsto.eventually hS,hC.comp q A.contDiff.contDiffAt,?_⟩
  intro v
  exact (congrArg (fun u:SpaceTimeModel=>c/K*‖v‖≤‖u‖) (heq v)).mpr (hJ'.2 v)
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_same_closed_physical_buffers_and_a_uniform_lower_jacobian_margin_transfer_to_all_real_euclidean_terminal_times_and_screen_directions
