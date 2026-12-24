import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_INSERT_ORIGINAL_TEST_R2
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_SOURCE_DENSITY_READ_R2

/-! The actual L² load sees the original chart test with its true
density, even though that same test vector is mean-normalized
before being admitted to the compact filling Hilbert space. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators ENNReal
noncomputable section
variable {B ι : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [T2Space B] [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B]
  [CompactSpace B] [Fintype ι]

theorem actualFilling_native_inserted_L2_load_exact_written_source
    (A : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume]
    (e : ι→OpenPartialHomeomorph B SpaceModel)
    (he : ∀ k,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (e k).symm (e k).target)
    (β : ι→B→ℝ) (βC : ∀ k,Continuous (β k)) (βS : ∀ k,tsupport (β k)⊆(e k).source)
    (q : B) (hq : ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A.chart q) (A.chart q).source)
    (O : Opens SpaceModel) (Ot : (O:Set SpaceModel)⊆(A.chart q).target)
    (φ : SpaceModel→ℝ) (T : SmoothLocalTest O φ) (f : Lp ℝ 2 A.volume)
    (f0 : (∫ x,f x ∂A.volume)=0) :
    let v : actualFillingSmoothMeanZeroCore A.volume :=
      ⟨actualFillingSubtractPhysicalMean A.volume (actualFillingZeroLift (A.chart q) φ),
        actualFilling_native_compact_test_is_member_of_actual_smooth_mean_zero_core A q hq O Ot φ T⟩
    let D := actualFillingNativeSmoothVariationalCore A.volume e he β βC βS
    let V := actualFillingNativeInsertSmoothTest A.volume e he β βC βS v
    (∫ x,inner ℝ (f x) (stationaryGraphCompleteScalar D V x) ∂A.volume)=
      ∫ y,φ y*(actualHorizontalChartDensity (A.metric q) y*f ((A.chart q).symm y)) := by
  classical
  intro v D V
  let μ := A.volume
  let Z := actualFillingZeroLift (A.chart q) φ
  have Zc := (actualFilling_chart_smooth_zero_lift (A.chart q) hq φ T.1 T.2.1 (T.2.2.trans Ot)).1
  let zI := actualFilling_compact_continuous_memLp μ Z Zc.continuous
  let zL := zI.toLp Z
  have mulRead (a b : ℝ) : inner ℝ a b=a*b := by
    first | rfl | (change b*a=a*b; exact mul_comm _ _)
  have fq : Integrable (fun x=>f x*Z x) μ := by
    apply (MeasureTheory.L2.integrable_inner f zL).congr
    filter_upwards [zI.coeFn_toLp] with x hx
    rw [mulRead,hx]
  have fI : Integrable (f:B→ℝ) μ :=
    (Lp.memLp f).integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have E := (actualFilling_native_insert_smooth_test_same_original_reads μ e he β βC βS v).1
  change (stationaryGraphCompleteScalar D V : B→ℝ)=ᵐ[μ] v.val at E
  calc
    _ = ∫ x,f x*actualFillingSubtractPhysicalMean μ Z x ∂μ := by
      apply integral_congr_ae
      filter_upwards [E] with x hx
      rw [mulRead,hx]
    _ = _ := actualFilling_true_normalized_test_source_reads_same_density A q O Ot φ T f
      (Lp.stronglyMeasurable f).measurable fI f0 fq

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_inserted_L2_load_exact_written_source