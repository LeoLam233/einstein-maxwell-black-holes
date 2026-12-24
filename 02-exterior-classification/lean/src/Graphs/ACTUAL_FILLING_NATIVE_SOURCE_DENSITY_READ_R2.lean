import TOD4_GRAPH_ACTUAL_FILLING_MEAN_ZERO_PHYSICAL_TEST_R2
import TOD4_GRAPH_ACTUAL_FILLING_COMPACT_PHYSICAL_DIVERGENCE_R2
import TOD4_GRAPH_ACTUAL_PHYSICAL_CHART_TEST_PAIRING_R4

/-! The weak inverse's fixed physical density supplies the
true local scalar load: precisely ρ₀ f, with no extra density
or tail. Normalizing the exact same compact chart test by its
global mean leaves this pairing unchanged. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open EMClassification.Tod3.SpinClifford EMClassification.Tod3.SpinWeak
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [T2Space B] [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B]

omit [ChartedSpace SpaceModel B] [T2Space B] in
theorem actualFilling_true_zero_lift_source_reads_same_density
    (A : ActualSpatialMetricAtlas B) (p : B) (O : Opens SpaceModel)
    (Ot : (O : Set SpaceModel)⊆(A.chart p).target)
    (φ : SpaceModel→ℝ) (φT : SmoothLocalTest O φ)
    (f : B→ℝ) (fM : Measurable f) :
    let e := A.chart p
    let ρ := actualHorizontalChartDensity (A.metric p)
    (∫ x,f x*actualFillingZeroLift e φ x ∂A.volume)=
      ∫ y,φ y*(ρ y*f (e.symm y)) := by
  classical
  intro e ρ
  let q := φ*ρ
  have ρC : ContDiffOn ℝ ∞ ρ O := by
    change ContDiffOn ℝ ∞ (fun y=>Real.sqrt ((A.metric p y).det)) O
    exact ((actualMatrix_det_contDiffOn e.target (A.metric p) (A.metricSmooth p)).mono Ot).sqrt
      (fun y hy=>(A.metricPositive p y (Ot hy)).ne')
  have qT : SmoothLocalTest O q :=
    actualFilling_written_local_current_compact_cutoff O φ (fun _=>ρ) φT (fun _=>ρC) (0:Ix3)
  have Q : actualFillingPhysicalChartTest A p q=actualFillingZeroLift e φ := by
    funext x
    by_cases h : x∈e.source
    · have nd : ρ (e x)≠0 := (Real.sqrt_pos.mpr (A.metricPositive p _ (e.map_source h))).ne'
      unfold actualFillingPhysicalChartTest actualFillingZeroLift
      rw [piecewise_eq_of_mem _ _ _ h,piecewise_eq_of_mem _ _ _ h]
      change (φ (e x)*ρ (e x))/ρ (e x)=φ (e x)
      rw [mul_div_cancel_right₀ _ nd]
    · unfold actualFillingPhysicalChartTest actualFillingZeroLift
      rw [piecewise_eq_of_notMem _ _ _ h,piecewise_eq_of_notMem _ _ _ h]
  have H := actualFilling_physical_chart_test_pairing A p q qT.1.continuous (qT.2.2.trans Ot) f fM
  rw [Q] at H
  calc
    _ = ∫ x,actualFillingZeroLift e φ x*f x ∂A.volume := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun _=>mul_comm _ _)
    _ = ∫ y,q y*f (e.symm y) := H
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun y=>mul_assoc (φ y) (ρ y) (f (e.symm y)))

omit [ChartedSpace SpaceModel B] [T2Space B] in
theorem actualFilling_true_normalized_test_source_reads_same_density
    (A : ActualSpatialMetricAtlas B) (p : B) (O : Opens SpaceModel)
    (Ot : (O : Set SpaceModel)⊆(A.chart p).target)
    (φ : SpaceModel→ℝ) (φT : SmoothLocalTest O φ)
    (f : B→ℝ) (fM : Measurable f) (fI : Integrable f A.volume) (f0 : (∫ x,f x ∂A.volume)=0)
    (fq : Integrable (fun x=>f x*actualFillingZeroLift (A.chart p) φ x) A.volume) :
    let e := A.chart p
    let ρ := actualHorizontalChartDensity (A.metric p)
    (∫ x,f x*actualFillingSubtractPhysicalMean A.volume (actualFillingZeroLift e φ) x ∂A.volume)=
      ∫ y,φ y*(ρ y*f (e.symm y)) := by
  intro e ρ
  rw [actualFilling_zero_mean_load_same_pairing_after_test_normalization _ _ _ f0 fI fq]
  exact actualFilling_true_zero_lift_source_reads_same_density A p O Ot φ φT f fM

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_true_zero_lift_source_reads_same_density
#print axioms EMClassification.Tod4.actualFilling_true_normalized_test_source_reads_same_density
