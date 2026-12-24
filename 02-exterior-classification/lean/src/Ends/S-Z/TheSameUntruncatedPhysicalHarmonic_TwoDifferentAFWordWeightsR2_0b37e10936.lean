import TOD4_GRAPH_ACTUAL_OUTER_SAME_HARMONIC_PHYSICAL_STATE_PURE_ALL_WORDS_R6
import TOD4_GRAPH_ACTUAL_OUTER_ORIGINAL_RECEIPT_TWIST_ALL_PHYSICAL_WORDS_R7
import TOD4_GRAPH_ACTUAL_BARE_RECEIPT_SAME_NORMALIZED_TWIST_SLICE_SMOOTH
import C30RSeat03ErnstTail

/-! The physical input to the positive-parameter asymptotically flat family
is one original harmonic chart, not arbitrary functions with the right falloff. -/
namespace EMClassification.C30RSeatEnds
open Set Function Filter Metric Tod4 Tod3.RestHarmonic
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M]
 [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
set_option autoImplicit false

abbrev AFPhysicalHarmonicSlots:=Option RestPhysicalComponent

def physicalHarmonicEndFieldBook (H:ClassificationInput (M:=M) (S:=S)) (τ:ℝ)
    (D:RestActualOriginalPhysicalEndReceipt H τ) (x:SpaceModel):AFPhysicalHarmonicSlots→ℝ
  | none=>restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ x)
  | some i=>D.A.toPhysicalChart.state τ i x

def originalPhysicalAFBookMetric (w:AFPhysicalHarmonicSlots→ℝ) : Matrix Ix4 Ix4 ℝ:=
  fun i j=>originalRestFlatMetric i j+w (some (Sum.inl (i,j)))

def originalPhysicalAFBookU (w:AFPhysicalHarmonicSlots→ℝ):ℂ:=
  (1-⟨-originalPhysicalAFBookMetric w 0 0-(w (some (Sum.inr false)))^2-(w (some (Sum.inr true)))^2,w none⟩)/2

theorem the_actual_harmonic_receipt_produces_the_full_smooth_metric_and_Ernst_word_prices_and_the_faster_actual_mixed_row_on_one_and_the_same_uncut_exterior
    (H:ClassificationInput (M:=M) (S:=S)) (τ:ℝ) (D:RestActualOriginalPhysicalEndReceipt H τ) :
    let f:=physicalHarmonicEndFieldBook H τ D
    let R:=max D.productRadius D.cutRadius
    let C:=D.A.toPhysicalChart
    ContDiffOn ℝ ∞ f (restActualExteriorOpen R) ∧
    (∀i,actualOuterAllCartesianWeightedRates (fun x=>f x i) 1 actualOuterPureWeight) ∧
    (∀j:Ix3,actualOuterAllCartesianWeightedRates (fun x=>originalPhysicalAFBookMetric (f x) j.succ 0) 2 actualOuterLogWeight) ∧
    (∀x,originalPhysicalAFBookMetric (f x)=C.metric (restTimeWrittenSlice τ x)) ∧
    ∀x,originalPhysicalAFBookU (f x)=c30rOriginalPhysicalU H τ D x :=by
  intro f R C
  let ψ:=restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
  have raw:=actualOuter_same_critical_chart_full_physical_state_and_mixed_rates D.critical D.cutDomain
  have psi:=actualOuter_original_receipt_normalized_twist_smooth_on_its_own_end H τ D
  have pri:=actualOuter_original_receipt_same_normalized_twist_has_all_log_words H τ D
  have metric(x:SpaceModel):originalPhysicalAFBookMetric (f x)=C.metric (restTimeWrittenSlice τ x):=by
    ext i j
    change originalRestFlatMetric i j+(C.metric (restTimeWrittenSlice τ x) i j-originalRestFlatMetric i j)=_
    ring
  refine ⟨contDiffOn_pi.mpr ?_,?_,?_,metric,?_⟩
  · intro i
    cases i with
    | none=>exact psi.mono (fun x hx=>(show D.productRadius<‖x‖ from (le_max_left D.productRadius D.cutRadius).trans_lt (show R<‖x‖ from hx)))
    | some i=>exact rest_original_stationary_state_smooth C τ i _ (fun x hx=>D.cutDomain x ((le_max_right _ _).trans_lt hx))
  · intro i
    cases i with
    | some i=>exact raw.1 i
    | none=>exact actualOuter_same_log_weight_can_pay_previous_pure_order _ 1 ((actualOuter_same_remainder_log_rate_conversion _ 2).2 pri)
  · intro j
    have same:(fun x=>originalPhysicalAFBookMetric (f x) j.succ 0)=(fun x=>C.metric (restTimeWrittenSlice τ x) 0 j.succ):=by
      funext x;rw [metric];exact congrArg (fun m:Matrix Ix4 Ix4 ℝ=>m 0 j.succ) (C.symmetric (restTimeWrittenSlice τ x))
    rw [same];exact raw.2 j
  · intro x
    let z:=restTimeWrittenSlice τ x
    change (1-(⟨-originalPhysicalAFBookMetric (f x) 0 0-(C.electric z)^2-(C.magnetic z)^2,ψ z⟩:ℂ))/2=(1-C.ernst ψ z)/2
    rw [metric]
    have ern:(⟨-C.metric z 0 0-(C.electric z)^2-(C.magnetic z)^2,ψ z⟩:ℂ)=C.ernst ψ z:=by
      apply Complex.ext <;> simp [RestActualStationaryChart.ernst,pow_two,Complex.mul_re,Complex.mul_im]
    rw [ern]

#print axioms the_actual_harmonic_receipt_produces_the_full_smooth_metric_and_Ernst_word_prices_and_the_faster_actual_mixed_row_on_one_and_the_same_uncut_exterior
end
end EMClassification.C30RSeatEnds
