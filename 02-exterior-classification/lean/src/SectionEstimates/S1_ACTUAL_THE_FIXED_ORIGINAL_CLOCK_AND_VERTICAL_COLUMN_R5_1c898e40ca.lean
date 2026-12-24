import TOD4_TOD5_S1_ACTUAL_THE_UNCHANGED_TRUE_NATIVE_PRODUCT_METRIC_RETAINS_BOTH_ACTUAL_PHYSICAL_SLOTS_AND_ITS_INVERSE_DERIVATIVE
import TOD4_TOD5_S1_ACTUAL_THE_SAME_PHYSICAL_GRAPH_CONORMAL_TRANSFERS_THROUGH_ITS_TRUE_FIXED_CLOCK_TRANSVERSE_SWITCH
import TOD4_S1_ACTUAL_PHYSICAL_CUT_CONE_CHART_TRANSITION_R3

namespace EMClassification.Tod4
open Set Filter Function Topology Metric
open scoped Manifold Topology ContDiff
noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel ∞ M]

theorem actualS1_ext_chart_change_has_the_exact_original_metric_transition_derivative
    (p q x : M) (P : x∈(extChartAt STModel p).source) (Q : x∈(extChartAt STModel q).source) :
    HasFDerivAt ((extChartAt STModel q)∘(extChartAt STModel p).symm)
      (actualTransitionJacobian p q x) ((extChartAt STModel p) x) := by
  let E := extChartAt STModel p
  let F := extChartAt STModel q
  let I := 𝓘(ℝ,SpaceTimeModel)
  have I₁ : ContMDiffAt I STModel ∞ E.symm (E x) :=
    (contMDiffOn_extChartAt_symm p).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds (E.map_source P))
  have I₂ : ContMDiffAt STModel I ∞ F (E.symm (E x)) := by
    rw [E.left_inv P]
    exact contMDiffAt_extChartAt' (by simpa only [F,extChartAt_source] using Q)
  have A : ContDiffAt ℝ ∞ (F∘E.symm) (E x) :=
    contMDiffAt_iff_contDiffAt.mp (I₂.comp (E x) I₁)
  have J := mfderiv_comp (E x) (I₂.mdifferentiableAt (by simp))
    (I₁.mdifferentiableAt (by simp))
  have eq : fderiv ℝ (F∘E.symm) (E x)=actualTransitionJacobian p q x := by
    apply ContinuousLinearMap.ext
    intro v
    have j := congrArg (fun L : SpaceTimeModel→L[ℝ]SpaceTimeModel=>L v) J
    rw [mfderiv_eq_fderiv] at j
    change (fderiv ℝ (F∘E.symm) (E x)) v=
      chartForward q (E.symm (E x)) (chartBackward p x v) at j
    rw [E.left_inv P] at j
    exact j.trans (actualTransitionJacobian_eval P Q v).symm
  exact eq ▸ (A.differentiableAt (by simp)).hasFDerivAt

set_option maxHeartbeats 3900000 in
/-- A genuine same-event chart germ, using the unchanged
clock and only a different transverse label, identifies
both slots of the original Lorentz metric. In particular
the literal time column is carried to itself. -/
theorem actualS1_fixed_clock_true_physical_switch_transports_the_whole_metric_and_the_same_time_column
    (g : MetricField M) (p q x : M) (P : x∈(extChartAt STModel p).source)
    (Q : x∈(extChartAt STModel q).source)
    (F G : ActualS1NativeProductModel→SpaceTimeModel)
    (a : SpaceModel→SpaceModel) (z : ActualS1NativeProductModel)
    (Fz : F z=(extChartAt STModel p) x) (Gz : G (z.1,a z.2)=(extChartAt STModel q) x)
    (FC : DifferentiableAt ℝ F z) (GC : DifferentiableAt ℝ G (z.1,a z.2))
    (AC : DifferentiableAt ℝ a z.2)
    (germ : (fun w : ActualS1NativeProductModel=>G (w.1,a w.2))=ᶠ[𝓝 z]
      ((extChartAt STModel q)∘(extChartAt STModel p).symm)∘F) :
    let J := (ContinuousLinearMap.fst ℝ ℝ SpaceModel).prod
      ((fderiv ℝ a z.2).comp (ContinuousLinearMap.snd ℝ ℝ SpaceModel))
    J (1,0)=(1,0) ∧ ∀ v, (J v).1=v.1 ∧
      ∀ w,actualS1NativeProductMetric (coordTensor g p) F z v w=
        actualS1NativeProductMetric (coordTensor g q) G (z.1,a z.2) (J v) (J w) := by
  intro J
  let Th := fun w : ActualS1NativeProductModel=>(w.1,a w.2)
  have TH : HasFDerivAt Th J z :=
    (ContinuousLinearMap.fst ℝ ℝ SpaceModel).hasFDerivAt.prodMk
      (AC.hasFDerivAt.comp z (ContinuousLinearMap.snd ℝ ℝ SpaceModel).hasFDerivAt)
  have B := (Fz.symm ▸ actualS1_ext_chart_change_has_the_exact_original_metric_transition_derivative p q x P Q :
    HasFDerivAt ((extChartAt STModel q)∘(extChartAt STModel p).symm)
      (actualTransitionJacobian p q x) (F z))
  have C₁ := GC.hasFDerivAt.comp z TH
  have C₂ := (B.comp z FC.hasFDerivAt).congr_of_eventuallyEq germ
  have eq := C₁.unique C₂
  have read (v : ActualS1NativeProductModel) :
      fderiv ℝ G (z.1,a z.2) (J v)=actualTransitionJacobian p q x (fderiv ℝ F z v) :=
    congrArg (fun L : ActualS1NativeProductModel→L[ℝ]SpaceTimeModel=>L v) eq
  refine ⟨?_,fun v=>⟨rfl,?_⟩⟩
  · simp [J]
  · intro w
    simp only [actualS1_native_product_metric_is_the_original_form_in_the_true_two_written_vectors]
    rw [Fz,Gz,read v,read w]
    exact (actualTensor_transition_pair g P Q (fderiv ℝ F z v) (fderiv ℝ F z w)).symm

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_ext_chart_change_has_the_exact_original_metric_transition_derivative
#print axioms EMClassification.Tod4.actualS1_fixed_clock_true_physical_switch_transports_the_whole_metric_and_the_same_time_column
