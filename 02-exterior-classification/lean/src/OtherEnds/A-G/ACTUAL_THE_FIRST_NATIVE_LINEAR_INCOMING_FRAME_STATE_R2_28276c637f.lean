import TOD6_OTHER_END_ACTUAL_TRUE_FIRST_SCREEN_SPATIAL_DERIVATIVES_ARE_CONTINUOUS_JOINTLY_OVER_ARBITRARY_TOPOLOGICAL_FRAME_FAMILIES_WITHOUT_DIFFERENTIATING_THE_FRAME_PARAMETER_R3
import TOD6_HORIZON_GENERATOR_CANONICAL_ACTUAL_EXP_SMOOTH_R2
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The uniform compact marked states may be rough, but their *ambient
chart coordinates* are smooth variables. These are derivatives of the same
physical exp, also away from the center. -/
theorem ClassificationInput.other_end_actual_original_linear_screen_and_native_mfderivatives_are_jointly_smooth_in_the_ambient_frame_coordinates
    (H:ClassificationInput (M:=M) (S:=S)) {P Q:Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] (b:P→M) (D:P→Q→L[ℝ]SpaceTimeModel)
    (x:P) (w:Q) (p:M) (hp:b x∈(extChartAt STModel p).source) (hb:ContinuousAt b x)
    (hB:ContDiffAt ℝ ∞ (fun y:P => (extChartAt STModel p) (b y)) x)
    (hD:ContDiffAt ℝ ∞ (fun y:P => (chartForward p (b y)).comp (D y)) x)
    {o:SpaceTimeModel} (A:ActualChartIVP (coordTensor H.g p) (extChartAt STModel p).target o)
    (hS:∀ j∈A.U,ContDiffAt ℝ ∞ A.sol j) (hA:phaseIn p (b x,D x w)∈A.domain) :
    let F:=fun (v:Q) (y:P) => H.actualExpBase (b y,D y v)
    (∀ᶠ u:Q×P in 𝓝 (w,x),F u.1 u.2∈(extChartAt STModel p).source) ∧
    ContDiffAt ℝ ∞ (fun u:Q×P => (extChartAt STModel p) (F u.1 u.2)) (w,x) ∧
      ∀ d:Q,ContDiffAt ℝ ∞ (fun u:Q×P => chartForward p (F u.1 u.2)
        (mfderiv 𝓘(ℝ,Q) STModel (fun v:Q => F v u.2) u.1 d)) (w,x) := by
  dsimp only
  let e:=extChartAt STModel p
  let z:Q×P:=(w,x)
  let B:=fun y:P => (chartForward p (b y)).comp (D y)
  let χ:=fun r:Q×P => (e (b r.2),B r.2 r.1)
  let π:Q×P→P:=Prod.snd
  have hBs : ContDiffAt ℝ ∞ (B ∘ π) z := hD.comp z contDiffAt_snd
  have hX : ContDiffAt ℝ ∞ ((fun y:P => e (b y)) ∘ π) z :=
    hB.comp (f:=π) z contDiffAt_snd
  have hU : ContDiffAt ℝ ∞ (fun r:Q×P => B r.2 r.1) z := hBs.clm_apply contDiffAt_fst
  have hχ : ContDiffAt ℝ ∞ χ z := hX.prodMk hU
  have hb' : ContinuousAt (b ∘ π) z := hb.comp (f:=π) continuous_snd.continuousAt
  have hRead:=H.other_end_actual_native_exp_has_one_exact_written_germ_over_any_moving_admitted_physical_phase
    (fun r:Q×P => b r.2) (fun r:Q×P => D r.2 r.1) z p hp hb' hU.continuousAt A hA
  have hζ : χ z∈A.domain := hA
  have hE : ContDiffAt ℝ ∞ A.exp (χ z) := A.actual_exp_contDiffAt_infty hS hζ
  refine ⟨hRead.mono (fun _ h => h.1),(hE.comp z hχ).congr_of_eventuallyEq (hRead.mono (fun _ h => h.2)),?_⟩
  intro d
  have hJ:= (hE.fderiv_right (by simp)).comp z hχ
  have hDir : ContDiffAt ℝ ∞ (fun r:Q×P => ((0:SpaceTimeModel),B r.2 d)) z :=
    contDiffAt_const.prodMk (hBs.clm_apply (contDiffAt_const (c:=d)))
  apply (hJ.clm_apply hDir).congr_of_eventuallyEq
  filter_upwards [hχ.continuousAt.preimage_mem_nhds (A.domain_open.mem_nhds hζ),
    hb'.preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds hp)] with r hr hs
  exact (H.other_end_actual_every_admitted_native_linear_screen_has_its_true_spatial_derivative_in_the_geodesic_flow
    (b r.2) p (D r.2) r.1 hs A hr).2 d

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_original_linear_screen_and_native_mfderivatives_are_jointly_smooth_in_the_ambient_frame_coordinates
