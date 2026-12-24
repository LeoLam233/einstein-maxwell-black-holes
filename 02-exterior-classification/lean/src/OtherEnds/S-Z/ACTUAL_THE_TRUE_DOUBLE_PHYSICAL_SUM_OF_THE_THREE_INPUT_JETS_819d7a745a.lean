import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_MOVING_EXPONENTIAL_HAS_THE_TRUE_WRITTEN_GERM_ZERO_LAUNCH_JET_AND_TWO_DERIVATIVES_AT_EACH_ADMITTED_PHASE
import TOD6_HORIZON_GENERATOR_CANONICAL_PHYSICAL_TUBE_DEFINITION_R2
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The exact germ and the two differentiations are taken on the composed
physical exponential. No input derivative or C² hypothesis refers to that
output map or to a substitute parametrized tube. -/
theorem ClassificationInput.other_end_actual_native_double_exp_at_rest_has_the_joint_physical_differential_and_genuine_C2
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (b:P→M) (u:(y:P)→TVec (b y))
    (v:(y:P)→TVec (H.actualExpBase (b y,u y))) (x:P) (p:M)
    (hp:b x∈(extChartAt STModel p).source) (hb:ContinuousAt b x) (hu₀:u x=0) (hv₀:v x=0)
    (B U V:P→L[ℝ]SpaceTimeModel) :
    let e := extChartAt STModel p
    let c := fun y:P => H.actualExpBase (b y,u y)
    let f := fun y:P => H.actualExpBase (c y,v y)
    let b₀ := fun y:P => e (b y)
    let u₀ := fun y:P => chartForward p (b y) (u y)
    let v₀ := fun y:P => chartForward p (c y) (v y)
    ContDiffAt ℝ (1+1) b₀ x → ContDiffAt ℝ (1+1) u₀ x → ContDiffAt ℝ (1+1) v₀ x →
    HasFDerivAt b₀ B x → HasFDerivAt u₀ U x → HasFDerivAt v₀ V x →
    (∀ᶠ y in 𝓝 x, f y∈e.source) ∧ ContDiffAt ℝ (1+1) (e ∘ f) x ∧ HasFDerivAt (e ∘ f) (B+U+V) x := by
  dsimp only
  intro hB hU hV hJB hJU hJV
  let e := extChartAt STModel p
  let c := fun y:P => H.actualExpBase (b y,u y)
  let o := e (b x)
  have hC₀ : c x=b x := by change H.actualExpBase (b x,u x)=b x; rw [hu₀]; exact congrArg Prod.fst (H.actualExpPhase_zero_launch (b x))
  have hp' : c x∈e.source := by rwa [hC₀]
  obtain ⟨A⟩ := actualChartIVP_exists H.g H.g_smooth H.lorentz p e.target
    (isOpen_extChartAt_target p) (Subset.refl _) o (e.map_source hp)
  have hDom : phaseIn p (b x,u x)∈A.domain := by
    change (o,chartForward p (b x) (u x))∈A.domain
    rw [hu₀,map_zero]
    exact A.domain_mem
  have hDom' : phaseIn p (c x,v x)∈A.domain := by
    change (e (c x),chartForward p (c x) (v x))∈A.domain
    rw [hv₀,map_zero,hC₀]
    exact A.domain_mem
  have hCE : ContDiffAt ℝ (1+1) (fun y:P => e (c y)) x :=
    H.other_end_actual_original_moving_physical_exp_is_twice_smooth_at_every_admitted_phase
      b u x p hp hb hB hU A hDom
  have hCS : ∀ᶠ y in 𝓝 x, c y∈e.source := (H.other_end_actual_native_exp_has_one_exact_written_germ_over_any_moving_admitted_physical_phase
    b u x p hp hb hU.continuousAt A hDom).mono (fun _ h => h.1)
  have hc' : ContinuousAt c x := by
    have heInv := (continuousOn_extChartAt_symm p).continuousAt ((isOpen_extChartAt_target p).mem_nhds (e.map_source hp'))
    have hC := heInv.comp (f:=fun y:P => e (c y)) hCE.continuousAt
    apply hC.congr
    filter_upwards [hCS] with y hy
    exact e.left_inv hy
  have hJC := H.other_end_actual_original_moving_zero_launch_differential_is_the_true_base_plus_direction
    b u x p hp hb hu₀ B U hJB hJU
  refine ⟨(H.other_end_actual_native_exp_has_one_exact_written_germ_over_any_moving_admitted_physical_phase
    c v x p hp' hc' hV.continuousAt A hDom').mono (fun _ h => h.1),?_,?_⟩
  · exact H.other_end_actual_original_moving_physical_exp_is_twice_smooth_at_every_admitted_phase
      c v x p hp' hc' hCE hV A hDom'
  · exact H.other_end_actual_original_moving_zero_launch_differential_is_the_true_base_plus_direction
      c v x p hp' hc' hv₀ (B+U) V hJC hJV

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_native_double_exp_at_rest_has_the_joint_physical_differential_and_genuine_C2
