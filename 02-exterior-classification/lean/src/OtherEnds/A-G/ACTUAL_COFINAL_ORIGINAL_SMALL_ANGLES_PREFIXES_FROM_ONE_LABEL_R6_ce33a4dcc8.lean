import TOD6_OTHER_END_ACTUAL_EVERY_TRUE_INCOMING_PREFIX_IN_ONE_MARKED_WINDOW_GETS_A_UNIFORM_POSITIVE_EXTENSION_R5
import TOD6_OTHER_END_ACTUAL_LOCAL_TRUE_BILATERAL_RESTART_CHART_READS_EVERY_RETAINED_MARKED_ENDPOINT_R3
import TOD6_OTHER_END_ACTUAL_EACH_OUTWARD_PREFIX_ENDPOINT_IS_IN_ITS_ORIGINAL_COMPACT_BOUNDED_TIME_ANNULUS
import TOD6_OTHER_END_ACTUAL_EITHER_SIGN_OF_ONE_NATIVE_BILATERAL_CHART_STARTS_AN_OUTWARD_GENUINE_PREFIX
import TOD6_OTHER_END_ACTUAL_THE_TRUE_COMPACT_ANNULUS_TURNS_UNIFORM_MARKED_WINDOW_RESTART_INTO_INDEFINITE_PREFIXES
open Set Filter Function Metric
open scoped Topology Manifold Matrix ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 1450000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]


/-- Genuine arbitrarily long unit prefixes from one fixed outward
corner. The finite-collar proof only extends each particular incoming
prefix. No complete curve, global orientation, global angle ODE or
uniform lifespan on noncompact data is assumed. -/
theorem OriginalKIDEndContext.other_end_actual_uniform_smallness_makes_arbitrarily_long_true_prefixes_from_one_fixed_label
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) (s : ℝ) (hs : s=1 ∨ s= -1) :
    ∃ R ≥ Q.selectedEnd.R₀, ∀ x₀ : Q.raw.outside, ∀ A b₀ : ℝ, R≤A →
    (∀ D : OtherEndOriginalCornerSheetRoom Q x₀ s, b₀<‖D.c.x‖ →
      Q.raw.otherEndActualCutBilinear Q.selectedEnd D.c.x (D.c.v-D.c.w) (D.c.v-D.c.w)<1) →
    ∀ B₀ : OtherEndOriginalCornerSheetRoom Q x₀ s, max A b₀<‖B₀.c.x‖ →
    ∀ T : ℝ, ∃ b>T, ∃ l, OtherEndMarkedCornerPrefix Q x₀ s A B₀.c.x B₀.c.l b l := by
  obtain ⟨a,ha,hChart⟩ := Q.other_end_actual_remote_corner_has_one_intrinsic_bilateral_restart_chart s hs
  obtain ⟨b,_,hAssemble⟩ := Q.other_end_actual_compact_true_marked_annuli_integrate_local_native_restarts s hs
  let R := max a b
  refine ⟨R,ha.trans (le_max_left _ _),?_⟩
  intro x₀ A b₀ hRA hCo B₀ hX
  have hAR : max a (max A b₀)≤max A b₀ :=
    max_le (((le_max_left a b).trans hRA).trans (le_max_left _ _)) le_rfl
  apply hAssemble x₀ A ((le_max_right _ _).trans hRA) B₀ ((le_max_left _ _).trans_lt hX)
  · obtain ⟨γ,g,L,hx,_,hl,_,_,hT,_⟩ := hChart x₀ A b₀ hCo B₀ (hAR.trans_lt hX)
    obtain ⟨b',hb',y,hP⟩ := other_end_actual_one_true_bilateral_chart_starts_a_positive_outward_matched_prefix γ L
      (hT.mono (fun _ h => h.2))
    exact ⟨b',hb',y,hx ▸ hl ▸ hP⟩
  · intro D hD
    obtain ⟨γ,g,L,_,hg0,_,_,hg,hArc,hRev⟩ := hChart x₀ A b₀ hCo D ((hAR.trans_lt hX).trans_le hD)
    exact other_end_actual_one_bilateral_marked_window_uniformly_extends_every_incoming_true_prefix
      D γ g L hg0 hg (hArc.mono (fun _ h => h.2)) hRev

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_uniform_smallness_makes_arbitrarily_long_true_prefixes_from_one_fixed_label
