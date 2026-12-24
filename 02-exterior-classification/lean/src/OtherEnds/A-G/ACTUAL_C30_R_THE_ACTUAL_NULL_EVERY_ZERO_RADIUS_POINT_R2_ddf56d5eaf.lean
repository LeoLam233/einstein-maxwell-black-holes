import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_MOVING_EXPONENTIAL_HAS_THE_TRUE_WRITTEN_GERM_ZERO_LAUNCH_JET_AND_TWO_DERIVATIVES_AT_EACH_ADMITTED_PHASE
import TOD6_OTHER_END_ACTUAL_AT_THE_TRUE_AXIS_OF_THE_ORIGINAL_DOUBLE_EXPONENTIAL_THE_EXACT_FRECHET_DERIVATIVE_IS_THE_INVERTIBLE_FOUR_PHYSICAL_COLUMNS_IN_ORDER
import TOD6_OTHER_END_ACTUAL_A_TRUE_SECOND_EXPONENTIAL_FROM_THE_MOVING_FIRST_SCREEN_BASE_AND_ITS_PHYSICAL_TRANSVERSE_HAS_A_SMOOTH_GENUINE_LOCAL_CHART_GERM_WITH_ACTUAL_SOURCES_FOR_BOTH_LAUNCHES_R3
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

theorem ClassificationInput.the_genuine_zero_radius_differential_of_the_physical_single_sheet_clock_collar_is_its_actual_sheet_differential_plus_the_same_normalized_outward_null_column
    (H:ClassificationInput (M:=M) (S:=S)) {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b:E→M)(N:(x:E)→TVec (b x))(x:E)(c:M)
    (hc:b x∈(extChartAt STModel c).source)(bc:ContinuousAt b x)
    (bs:ContDiffAt ℝ ∞ (fun y:E=>extChartAt STModel c (b y)) x)
    (ns:ContDiffAt ℝ ∞ (fun y:E=>chartForward c (b y) (N y)) x):
    let e:=extChartAt STModel c
    let S:=fun z:ℝ×E=>H.actualExpBase (b z.2,z.1 • N z.2)
    let D:=fderiv ℝ (fun y:E=>e (b y)) x
    S (0,x)=b x ∧ ContDiffAt ℝ ∞ (e ∘ S) (0,x) ∧
       ∀w:ℝ×E,fderiv ℝ (e ∘ S) (0,x) w=D w.2+w.1 • chartForward c (b x) (N x):=by
  intro e S D
  let P:=ContinuousLinearMap.snd ℝ ℝ E
  let R:=ContinuousLinearMap.fst ℝ ℝ E
  let q:ℝ×E:=(0,x)
  let Z:=fun y:ℝ×E=>b y.2
  let V:=fun y:ℝ×E=>y.1 • N y.2
  let L:=fun y:E=>chartForward c (b y) (N y)
  have bs₀:HasFDerivAt (fun y:E=>e (b y)) D (P q):=(bs.differentiableAt (by simp)).hasFDerivAt
  have ns₀:HasFDerivAt L (fderiv ℝ L x) (P q):=(ns.differentiableAt (by simp)).hasFDerivAt
  have base:HasFDerivAt (fun y:ℝ×E=>e (Z y)) (D.comp P) q:=
    bs₀.comp q P.hasFDerivAt
  have dir:HasFDerivAt (fun y:ℝ×E=>chartForward c (Z y) (V y)) (R.smulRight (L x)) q:=by
    have v:HasFDerivAt (fun y:ℝ×E=>L y.2) ((fderiv ℝ L x).comp P) q:=
      ns₀.comp q P.hasFDerivAt
    have zero:R q=0:=rfl
    have h:=horizon_actual_tube_zero_height_velocity_jet R.hasFDerivAt v zero
    apply h.congr_of_eventuallyEq
    exact Eventually.of_forall (fun y=>(chartForward c (Z y)).map_smul y.1 (N y.2))
  have jet:=H.other_end_actual_original_moving_zero_launch_differential_is_the_true_base_plus_direction Z V q c hc
    (bc.comp continuousAt_snd) (zero_smul ℝ (N x)) (D.comp P) (R.smulRight (L x)) base dir
  obtain ⟨zero,_,sm⟩:=H.other_end_actual_the_true_exponential_from_a_moving_screen_and_its_actual_transverse_is_smooth_at_zero_height b N x c hc bc bs ns
  refine ⟨zero,sm,fun w=>?_⟩
  change fderiv ℝ (fun y:ℝ×E=>e (H.actualExpBase (Z y,V y))) q w=_
  rw [jet.fderiv];rfl
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_genuine_zero_radius_differential_of_the_physical_single_sheet_clock_collar_is_its_actual_sheet_differential_plus_the_same_normalized_outward_null_column
