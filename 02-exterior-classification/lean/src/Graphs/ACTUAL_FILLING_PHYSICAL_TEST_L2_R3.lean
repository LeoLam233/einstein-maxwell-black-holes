import TOD4_GRAPH_ACTUAL_FILLING_SPLIT_WEIGHT_TEST
import TOD4_GRAPH_ACTUAL_FILLING_GLOBAL_VARIATIONAL_SLOTS_R6

/-! Compact coordinate tests divided by the actual metric density
are genuine L² elements. A single-slot probe reads one original
weighted chart derivative in the finite Hilbert gradient. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open EMClassification.Tod3.SpinClifford
open scoped Topology BigOperators ENNReal
noncomputable section
variable {B : Type*} [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]
  [Nonempty B] [SecondCountableTopology B]

theorem actualFilling_physical_compact_probe_memLp
    (A : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume]
    (p : B) (φ : SpaceModel→ℝ) (φC : Continuous φ) (φK : HasCompactSupport φ)
    (φS : tsupport φ⊆(A.chart p).target) :
    MemLp (actualFillingPhysicalChartTest A p φ) 2 A.volume := by
  classical
  let e := A.chart p
  let ρ := actualHorizontalChartDensity (A.metric p)
  let J := actualFillingPhysicalChartTest A p φ
  have Jm := actualFilling_physical_chart_test_measurable A p φ φC
  by_cases n : (tsupport φ).Nonempty
  · obtain ⟨a,ha,hmin⟩ := φK.exists_isMinOn n ((A.chartDensity_continuousOn p).mono φS)
    obtain ⟨c,hc⟩ := φK.exists_bound_of_continuousOn φC.continuousOn
    have a0 : 0<ρ a := Real.sqrt_pos.mpr (A.metricPositive p a (φS ha))
    have c0 : 0≤c := (norm_nonneg (φ a)).trans (hc a ha)
    refine MemLp.of_bound Jm.aestronglyMeasurable (c/ρ a) (Eventually.of_forall (fun x=>?_))
    by_cases hx : x∈e.source
    · change ‖J x‖≤c/ρ a
      unfold J actualFillingPhysicalChartTest
      rw [piecewise_eq_of_mem _ _ _ hx]
      change ‖φ (e x)/ρ (e x)‖≤c/ρ a
      by_cases s : e x∈tsupport φ
      · have z0 : 0<ρ (e x) := a0.trans_le (hmin s)
        rw [norm_div,Real.norm_of_nonneg z0.le]
        exact (div_le_div_of_nonneg_right (hc _ s) z0.le).trans
          (div_le_div_of_nonneg_left c0 a0 (hmin s))
      · rw [image_eq_zero_of_notMem_tsupport s,zero_div,norm_zero]
        exact div_nonneg c0 a0.le
    · change ‖J x‖≤c/ρ a
      unfold J actualFillingPhysicalChartTest
      rw [piecewise_eq_of_notMem _ _ _ hx,norm_zero]
      exact div_nonneg c0 a0.le
  · refine MemLp.of_bound Jm.aestronglyMeasurable 0 (Eventually.of_forall (fun x=>?_))
    have z (y : SpaceModel) : φ y=0 := image_eq_zero_of_notMem_tsupport (fun h=>n ⟨y,h⟩)
    change ‖J x‖≤0
    unfold J actualFillingPhysicalChartTest
    by_cases hx : x∈e.source
    · rw [piecewise_eq_of_mem _ _ _ hx,z,zero_div,norm_zero]
    · rw [piecewise_eq_of_notMem _ _ _ hx,norm_zero]

def actualFillingSingleProbe {ι : Type*} [Fintype ι] (k : ι) (i : Ix3) :
    ℝ→L[ℝ] ActualFillingGradientSlots ι := by
  classical
  exact (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (k,i) (1:ℝ))

theorem actualFilling_single_probe_reads_slot {ι : Type*} [Fintype ι]
    (k : ι) (i : Ix3) (s : ℝ) (W : ActualFillingGradientSlots ι) :
    inner ℝ (actualFillingSingleProbe k i s) W=s*W (k,i) := by
  classical
  rw [actualFillingSingleProbe,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,
    real_inner_smul_left]
  congr 1
  rw [EuclideanSpace.inner_single_left]
  simp
theorem actualFilling_physical_single_probe_memLp {ι : Type*} [Fintype ι]
    (A : ActualSpatialMetricAtlas B) (p : B) (φ : SpaceModel→ℝ) (k : ι) (i : Ix3)
    (P : MemLp (actualFillingPhysicalChartTest A p φ) 2 A.volume) :
    MemLp (fun x=>actualFillingSingleProbe k i (actualFillingPhysicalChartTest A p φ x)) 2 A.volume :=
  (actualFillingSingleProbe k i).comp_memLp' P

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_physical_compact_probe_memLp
#print axioms EMClassification.Tod4.actualFilling_single_probe_reads_slot
#print axioms EMClassification.Tod4.actualFilling_physical_single_probe_memLp