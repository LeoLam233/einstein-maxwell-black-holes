import TOD6_HORIZON_GENERATOR_CANONICAL_PHYSICAL_TUBE_TWO_LAUNCHES_R3
import TOD6_HORIZON_GENERATOR_ACTUAL_EXP_LAUNCH_DERIVATIVE
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- At an admissible nonzero phase the same physical, total-choice exponential
has an actual original-chart germ, including source membership and the full
written joint map. This is what permits differentiating it. -/
theorem ClassificationInput.other_end_actual_native_exp_has_one_exact_written_germ_over_any_moving_admitted_physical_phase
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} [TopologicalSpace P]
    (b:P→M) (w:(y:P)→TVec (b y)) (x:P) (p:M) (hp:b x∈(extChartAt STModel p).source)
    (hb:ContinuousAt b x) (hv:ContinuousAt (fun y => chartForward p (b y) (w y)) x)
    {o:SpaceTimeModel} (A:ActualChartIVP (coordTensor H.g p) (extChartAt STModel p).target o)
    (hA:phaseIn p (b x,w x)∈A.domain) :
    ∀ᶠ y in 𝓝 x, H.actualExpBase (b y,w y)∈(extChartAt STModel p).source ∧
      (extChartAt STModel p) (H.actualExpBase (b y,w y))=A.exp (phaseIn p (b y,w y)) := by
  let e := extChartAt STModel p
  let m := fun y:P => phaseIn p (b y,w y)
  have hC : ContinuousAt (fun y:P => e (b y)) x := ((continuousOn_extChartAt p).continuousAt
    ((isOpen_extChartAt_source p).mem_nhds hp)).comp (f:=b) hb
  have hm : ContinuousAt m x := hC.prodMk hv
  filter_upwards [hb.preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds hp),
    hm.preimage_mem_nhds (A.domain_open.mem_nhds hA)] with y hy hdom
  exact H.horizon_actual_exp_of_physical_launch_same_chart p A (Subset.refl _) hy hdom

/-- At a moving zero displacement the original physical launch derivative is the
sum of the true base and true direction derivatives in the same chart. -/
theorem ClassificationInput.other_end_actual_original_moving_zero_launch_differential_is_the_true_base_plus_direction
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (b:P→M) (w:(y:P)→TVec (b y)) (x:P) (p:M) (hp:b x∈(extChartAt STModel p).source)
    (hb:ContinuousAt b x) (h0:w x=0) (B W:P→L[ℝ]SpaceTimeModel)
    (hB:HasFDerivAt (fun y => (extChartAt STModel p) (b y)) B x)
    (hW:HasFDerivAt (fun y => chartForward p (b y) (w y)) W x) :
    HasFDerivAt (fun y => (extChartAt STModel p) (H.actualExpBase (b y,w y))) (B+W) x := by
  let e := extChartAt STModel p
  let o := e (b x)
  obtain ⟨A⟩ := actualChartIVP_exists H.g H.g_smooth H.lorentz p e.target
    (isOpen_extChartAt_target p) (Subset.refl _) o (e.map_source hp)
  have hrest : chartForward p (b x) (w x)=0 := by rw [h0,map_zero]
  have hA : phaseIn p (b x,w x)∈A.domain := by
    change (o,chartForward p (b x) (w x))∈A.domain
    rw [hrest]
    exact A.domain_mem
  have hReal := H.other_end_actual_native_exp_has_one_exact_written_germ_over_any_moving_admitted_physical_phase
    b w x p hp hb hW.continuousAt A hA
  have hD := A.exp_same_launch_hasFDerivAt hB hW rfl hrest
  apply hD.congr_of_eventuallyEq
  exact hReal.mono (fun _ h => h.2)

/-- Two derivatives of the true geodesic exponential at a genuine admitted
nearby, not necessarily zero, phase in an original chart. -/
theorem ClassificationInput.other_end_actual_original_moving_physical_exp_is_twice_smooth_at_every_admitted_phase
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (b:P→M) (w:(y:P)→TVec (b y)) (x:P) (p:M) (hp:b x∈(extChartAt STModel p).source)
    (hb:ContinuousAt b x)
    (hB:ContDiffAt ℝ (1+1) (fun y => (extChartAt STModel p) (b y)) x)
    (hW:ContDiffAt ℝ (1+1) (fun y => chartForward p (b y) (w y)) x)
    {o:SpaceTimeModel} (A:ActualChartIVP (coordTensor H.g p) (extChartAt STModel p).target o)
    (hA:phaseIn p (b x,w x)∈A.domain) :
    ContDiffAt ℝ (1+1) (fun y => (extChartAt STModel p) (H.actualExpBase (b y,w y))) x := by
  let m := fun y:P => phaseIn p (b y,w y)
  have hm : ContDiffAt ℝ (1+1) m x := hB.prodMk hW
  have he : ContDiffAt ℝ (1+1) A.exp (m x) := (A.joint_regular hA).snd
  have hC := he.comp x hm
  apply hC.congr_of_eventuallyEq
  exact (H.other_end_actual_native_exp_has_one_exact_written_germ_over_any_moving_admitted_physical_phase
    b w x p hp hb hW.continuousAt A hA).mono (fun _ h => h.2)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_native_exp_has_one_exact_written_germ_over_any_moving_admitted_physical_phase
#print axioms EMClassification.ClassificationInput.other_end_actual_original_moving_zero_launch_differential_is_the_true_base_plus_direction
#print axioms EMClassification.ClassificationInput.other_end_actual_original_moving_physical_exp_is_twice_smooth_at_every_admitted_phase
