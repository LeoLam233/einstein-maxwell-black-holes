import TOD6_HORIZON_GENERATOR_NULL_NONORTHOGONAL_SMOOTH
import TOD6_HORIZON_GENERATOR_ACTUAL_CANONICAL_PHYSICAL_TRANSVERSE_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_COFINAL_ORIGINAL_PATH_CHART_CLOCK
open Set Filter Function Metric
open scoped Topology Manifold Matrix ContDiff BigOperators
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1450000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]


/-- The canonical null launch phase varies continuously in the original
chart when the four physical input vectors do. The old generator proof
need not posit an unrelated continuous transverse vector field. -/
theorem ClassificationInput.other_end_actual_canonical_null_phase_is_smooth_to_the_same_order_as_the_original_four_input_frames
    (H : ClassificationInput (M:=M) (S:=S)) {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (j:ℕ)
    (b : P→M) (k U V W : (q : P)→TVec (b q)) (x : P)
    (hb : ContinuousAt b x) (p : M) (hp : b x∈(extChartAt STModel p).source)
    (hCoord : ContDiffAt ℝ j (fun q => (extChartAt STModel p) (b q)) x)
    (hk : ContDiffAt ℝ j (fun q => chartForward p (b q) (k q)) x)
    (hu : ContDiffAt ℝ j (fun q => chartForward p (b q) (U q)) x)
    (hv : ContDiffAt ℝ j (fun q => chartForward p (b q) (V q)) x)
    (hw : ContDiffAt ℝ j (fun q => chartForward p (b q) (W q)) x)
    (hkt : H.g (b x) (k x) (W x)≠0) (hDet : horizonScreenGramDet (H.g (b x)) (U x) (V x)≠0) :
    ContDiffAt ℝ j (fun q => ((extChartAt STModel p) (b q),chartForward p (b q)
      (H.originalHorizonPhysicalTransverse (b q) (k q) (U q) (V q) (W q)))) x := by
  let e := extChartAt STModel p
  let B := fun q => chartB (coordTensor H.g p) (e (b q))
  let F := fun (v : (q:P)→TVec (b q)) q => chartForward p (b q) (v q)
  have hRaw : ContDiffAt ℝ ∞ (chartB (coordTensor H.g p)) (e (b x)) :=
    (actualChartB_smooth H.g H.g_smooth p).contDiffAt ((isOpen_extChartAt_target p).mem_nhds (e.map_source hp))
  let C := fun y:P => e (b y)
  let T := chartB (coordTensor H.g p)
  have hC : ContDiffAt ℝ j C x := hCoord
  have hT : ContDiffAt ℝ j T (C x) := hRaw.of_le (show (j:WithTop ENat)≤∞ by simp)
  have hM : ContDiffAt ℝ j (T ∘ C) x := hT.comp x hC
  have hB (v w : TVec (b x)) : B x (chartForward p (b x) v) (chartForward p (b x) w)=H.g (b x) v w := by
    dsimp only [B,e]
    rw [chartB_read_at_source H.g p (b x) hp,chartBackward_forward p (b x) hp v,chartBackward_forward p (b x) hp w]
  have hkt' : B x (F k x) (F W x)≠0 := by
    dsimp only [F]; rwa [hB]
  have hDet' : horizonScreenGramDet (B x) (F U x) (F V x)≠0 := by
    have hUU := hB (U x) (U x)
    have hVV := hB (V x) (V x)
    have hUV := hB (U x) (V x)
    change B x (chartForward p (b x) (U x)) (chartForward p (b x) (U x)) *
      B x (chartForward p (b x) (V x)) (chartForward p (b x) (V x)) -
      (B x (chartForward p (b x) (U x)) (chartForward p (b x) (V x)))^2 ≠ 0
    rw [hUU,hVV,hUV]
    exact hDet
  have hL := horizon_generator_null_nonorthogonal_contDiffAt B (F k) (F U) (F V) (F W) hM hk hu hv hw hkt' hDet'
  refine hCoord.prodMk (hL.congr_of_eventuallyEq ?_)
  filter_upwards [hb.tendsto.eventually ((isOpen_extChartAt_source p).mem_nhds hp)] with y hy
  exact H.original_horizon_physical_transverse_written p (b y) hy (k y) (U y) (V y) (W y)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_canonical_null_phase_is_smooth_to_the_same_order_as_the_original_four_input_frames
