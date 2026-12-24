import TOD2_FORWARD_KN_ACTUAL_THE_RAW_ADM_ERNST_AND_THE_ORIGINAL_KILLING_SECTION_DEFINE_ONE_GLOBAL_TRANSFORMED_METRIC_WHOSE_NATIVE_TENSOR_PULL_IS_THE_CERTIFIED_FORWARD_TRANSFORM_M83

/-! The full global sharp tensor at an actual physical event pulls
back by its actual spacetime differential, in any receiving axes.
The local clock is literally the original section clock composed
with that differential; it is not an independently selected clock. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Function Tod4 SpinClifford RestHarmonic Recovery ChartCovariance
  StationaryRicci StationaryTransform StationaryRotation
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

theorem the_true_stationary_rank_metric_intertwines_an_actual_physical_spacetime_differential_with_the_same_clock_and_primitive
    (B G : ChartBilinear) (T S : SpaceTimeModel) (L : SpaceTimeModel→L[ℝ]SpaceTimeModel)
    (dt : SpaceTimeModel→L[ℝ]ℝ) (d : ℝ)
    (bg : ∀u v,B u v=G (L u) (L v)) (ts : L T=S) :
    let R := knActualOriginalSectionRankCLM T (knActualOriginalSectionPrimitiveCLM B T (dt.comp L) d) d
    let A := knActualOriginalSectionRankCLM S (knActualOriginalSectionPrimitiveCLM G S dt d) d
    (∀v,L (R v)=A (L v)) ∧
    ∀v w,knActualOriginalSectionTransformedMetricCLM B T (dt.comp L) d v w=
      knActualOriginalSectionTransformedMetricCLM G S dt d (L v) (L w) := by
  intro R A
  have e (v : SpaceTimeModel) : L (R v)=A (L v) := by
    change L (v+(d⁻¹*(-(d/(1+B T T))*B T v+(1-d/(1+B T T))*dt (L v))) • T)=
      L v+(d⁻¹*(-(d/(1+G S S))*G S (L v)+(1-d/(1+G S S))*dt (L v))) • S
    rw [map_add,map_smul,bg T T,bg T v,ts]
  refine ⟨e,?_⟩
  intro v w
  change d*B (R v) (R w)=d*G (A (L v)) (A (L w))
  rw [bg,e v,e w]

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel ∞ M] [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

theorem each_actual_finite_positive_spacetime_writer_reads_the_whole_true_original_sharp_tensor_by_its_literally_composed_section_clock
    (H : ClassificationInput (M:=M) (S:=S)) {τ : ℝ} (D : RestActualOriginalPhysicalEndReceipt H τ)
    (σ : OrbitSpace H.flow H.outside→H.actualOutsideOpen)
    (X : SpaceTimeModel→M) (z : SpaceTimeModel) (B : ChartBilinear) (T : SpaceTimeModel) :
    let x := X z
    let L := mfderiv STModel STModel X z
    let U := (1-knActualRawPhysicalMarkedErnst H D x)/2
    let dt := mfderiv STModel RModel (actualRecoveryOriginalSectionClock H D σ) x
    (∀u v,B u v=H.g x (L u) (L v)) → L T=D.a⁻¹ • H.T x →
    ∀v w,knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ x (L v) (L w)=
      knActualOriginalSectionTransformedMetricCLM B T (dt.comp L) (Complex.normSq U) v w := by
  intro x L U dt bg ts v w
  change knActualOriginalSectionTransformedMetricCLM (H.g x) (D.a⁻¹ • H.T x) dt
      (Complex.normSq (chiAngle U (Real.pi/2))) (L v) (L w)=_
  have chi : chiAngle U (Real.pi/2)=U := by
    change U+(↑(Real.cos (Real.pi/2)) : ℂ)*(1-U)=U
    rw [Real.cos_pi_div_two,Complex.ofReal_zero,zero_mul,add_zero]
  rw [chi]
  exact ((the_true_stationary_rank_metric_intertwines_an_actual_physical_spacetime_differential_with_the_same_clock_and_primitive
    B (H.g x) T (D.a⁻¹ • H.T x) L dt (Complex.normSq U) bg ts).2 v w).symm

#print axioms the_true_stationary_rank_metric_intertwines_an_actual_physical_spacetime_differential_with_the_same_clock_and_primitive
#print axioms each_actual_finite_positive_spacetime_writer_reads_the_whole_true_original_sharp_tensor_by_its_literally_composed_section_clock
end
end EMClassification.Tod3.C30RSeatFlux
