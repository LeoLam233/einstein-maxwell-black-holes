import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_MOVING_EXPONENTIAL_HAS_THE_TRUE_WRITTEN_GERM_ZERO_LAUNCH_JET_AND_TWO_DERIVATIVES_AT_EACH_ADMITTED_PHASE
import TOD6_OTHER_END_ACTUAL_ACTUAL_PHYSICAL_EXPONENTIAL_WITH_MOVING_BASE_AND_DIRECTION_IS_CONTINUOUS_AT_EVERY_ADMITTED_INITIAL_PHASE
import TOD6_HORIZON_GENERATOR_CANONICAL_ACTUAL_EXP_SMOOTH_R2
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


theorem ClassificationInput.other_end_actual_the_true_exponential_from_a_moving_screen_and_its_actual_transverse_is_smooth_at_zero_height
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (F:P→M) (N:(t:P)→TVec (F t)) (x:P) (j:M) (hx:F x∈(extChartAt STModel j).source) (hF:ContinuousAt F x)
    (hW:ContDiffAt ℝ ∞ (fun t:P => (extChartAt STModel j) (F t)) x)
    (hN:ContDiffAt ℝ ∞ (fun t:P => chartForward j (F t) (N t)) x) :
    let Ψ:=fun v:ℝ×P => H.actualExpBase (F v.2,v.1 • N v.2)
    Ψ (0,x)=F x ∧ (∀ᶠ v:ℝ×P in 𝓝 (0,x),F v.2∈(extChartAt STModel j).source ∧ Ψ v∈(extChartAt STModel j).source) ∧
      ContDiffAt ℝ ∞ (fun v:ℝ×P => (extChartAt STModel j) (Ψ v)) (0,x) := by
  dsimp only
  let e:=extChartAt STModel j
  let z:ℝ×P:=(0,x)
  let b:=fun v:ℝ×P => F v.2
  let u:=fun v:ℝ×P => v.1 • N v.2
  have hb : ContinuousAt b z := hF.comp (f:=Prod.snd) continuous_snd.continuousAt
  have hB : ContDiffAt ℝ ∞ (fun v:ℝ×P => e (b v)) z := hW.comp (f:=Prod.snd) z contDiffAt_snd
  have hU₁ : ContDiffAt ℝ ∞ (fun v:ℝ×P => v.1 • chartForward j (b v) (N v.2)) z :=
    contDiffAt_fst.smul (hN.comp (f:=Prod.snd) z contDiffAt_snd)
  have hU : ContDiffAt ℝ ∞ (fun v:ℝ×P => chartForward j (b v) (u v)) z := by
    apply hU₁.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun v:ℝ×P => (chartForward j (b v)).map_smul v.1 (N v.2))
  let χ:=fun v:ℝ×P => phaseIn j (b v,u v)
  have hχ : ContDiffAt ℝ ∞ χ z := hB.prodMk hU
  obtain ⟨A,hA⟩:=actualChartIVP_exists_smooth H.g H.g_smooth H.lorentz j e.target (isOpen_extChartAt_target j) (Subset.refl _) (e (F x)) (e.map_source hx)
  have h0 : χ z∈A.domain := by
    change (e (F x),chartForward j (F x) ((0:ℝ) • N x))∈A.domain
    rw [zero_smul,(chartForward j (F x)).map_zero]
    exact A.domain_mem
  have hExact:=H.other_end_actual_native_exp_has_one_exact_written_germ_over_any_moving_admitted_physical_phase b u z j hx hb hU.continuousAt A h0
  have hBase:∀ᶠ v:ℝ×P in 𝓝 z,b v∈e.source := hb.preimage_mem_nhds ((isOpen_extChartAt_source j).mem_nhds hx)
  refine ⟨?_,hBase.and (hExact.mono (fun _ h => h.1)),?_⟩
  · change H.actualExpBase (F x,(0:ℝ) • N x)=F x
    rw [zero_smul]
    exact congrArg Prod.fst (H.actualExpPhase_zero_launch (F x))
  · exact ((A.actual_exp_contDiffAt_infty hA h0).comp z hχ).congr_of_eventuallyEq (hExact.mono (fun _ h => h.2))

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_the_true_exponential_from_a_moving_screen_and_its_actual_transverse_is_smooth_at_zero_height
