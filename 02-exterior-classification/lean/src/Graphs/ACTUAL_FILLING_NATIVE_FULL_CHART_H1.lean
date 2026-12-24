import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_COMPLETED_WEAK_CHART_R9
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_ROUGH_GRADIENT_L2_R5
import TOD4_GRAPH_ACTUAL_PHYSICAL_CHART_AE_FROM_GLOBAL

/-! Pass the exact two native L² slots to the original
three-coordinate H¹ test, simultaneously with a true smooth
representative of the same physical load. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology Manifold ContDiff ENNReal
noncomputable section
variable {B ι : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [T2Space B] [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B]
  [CompactSpace B] [Fintype ι]

theorem actualFilling_native_same_buffer_full_written_H1
    (A : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume]
    (p : ι→B) (he : ∀ i,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart (p i)).symm (A.chart (p i)).target)
    (β : ι→B→ℝ) (βC : ∀ i,Continuous (β i)) (βS : ∀ i,tsupport (β i)⊆(A.chart (p i)).source)
    (k : ι) (K : Set B) (Kc : IsCompact K) (Kn : K.Nonempty) (Ks : K⊆(A.chart (p k)).source)
    (O : Opens SpaceModel) (OK : (O:Set SpaceModel)⊆(A.chart (p k)) '' K)
    (δ : ℝ) (δ₀ : 0<δ) (low : ∀ y∈O,δ≤|β k ((A.chart (p k)).symm y)|)
    (U : StationaryGraphCompleted (actualFillingNativeSmoothVariationalCore A.volume (fun i=>A.chart (p i))
      he β βC βS)) :
    let D := actualFillingNativeSmoothVariationalCore A.volume (fun i=>A.chart (p i)) he β βC βS
    let e := A.chart (p k)
    let u := fun y=>stationaryGraphCompleteScalar D U (e.symm y)
    let G := fun i y=>stationaryGraphCompleteGradient D U (e.symm y) (k,i)/β k (e.symm y)
    IsFiniteMeasure ((volume : Measure SpaceModel).restrict O) ∧
    MemLp u 2 ((volume : Measure SpaceModel).restrict O) ∧
    (∀ i,MemLp (G i) 2 ((volume : Measure SpaceModel).restrict O)) ∧
    ∀ i,TestedWeakDerivative (volume : Measure SpaceModel) O (endUnitAxis i) u (G i) := by
  intro D e u G
  have Ot : (O:Set SpaceModel)⊆e.target := by
    rintro y hy
    obtain ⟨x,hx,rfl⟩ := OK hy
    exact e.map_source (Ks hx)
  have T : IsCompact (e '' K) := Kc.image_of_continuousOn (e.continuousOn.mono Ks)
  have bC : ContinuousOn (β k ∘ e.symm) O :=
    ((βC k).comp_continuousOn e.continuousOn_symm).mono Ot
  have b0 (y : SpaceModel) (hy : y∈O) : β k (e.symm y)≠0 :=
    abs_pos.mp (δ₀.trans_le (low y hy))
  refine ⟨⟨?_⟩,?_,?_,?_⟩
  · rw [Measure.restrict_apply_univ]
    exact (measure_mono OK).trans_lt T.measure_lt_top
  · exact (actualFilling_physical_compact_chart_memLp A (p k) K Kc Kn Ks
      (stationaryGraphCompleteScalar D U) 2 (Lp.memLp (stationaryGraphCompleteScalar D U))).mono_measure
        (Measure.restrict_mono OK le_rfl)
  · intro i
    exact (actualFilling_native_divided_physical_gradient_locally_L2 A (p k) K Kc Kn Ks O OK
      (β k∘e.symm) bC δ δ₀ low (stationaryGraphCompleteGradient D U) k i).1
  · intro i
    exact actualFilling_native_completion_same_ordinary_weak_derivative A p he β βC βS k i O Ot b0 U

omit [ChartedSpace SpaceModel B] [CompactSpace B] [Fintype ι] in
theorem actualFilling_native_written_test_pass_to_same_physical_load_representative
    (A : ActualSpatialMetricAtlas B) (p : B) (K : Set B) (Kc : IsCompact K)
    (Kn : K.Nonempty) (Ks : K⊆(A.chart p).source)
    (O : Opens SpaceModel) (OK : (O:Set SpaceModel)⊆(A.chart p) '' K)
    (f g : B→ℝ) (same : f=ᵐ[A.volume] g)
    (φ : SpaceModel→ℝ) (T : SmoothLocalTest O φ) :
    let e := A.chart p
    let ρ := actualHorizontalChartDensity (A.metric p)
    (∫ y,φ y*(ρ y*f (e.symm y)))=∫ y,φ y*(ρ y*g (e.symm y)) := by
  intro e ρ
  have M : MeasurableSet (e '' K) := nullArea_regular_image_borel e Kc.isClosed.measurableSet Ks
  have H := actualFilling_physical_compact_chart_preserves_ae_eq A p K Kc Kn Ks f g same
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' M).mp H] with y h
  by_cases hy : y∈O
  · exact congrArg (fun d : ℝ=>φ y*(ρ y*d)) (h (OK hy))
  · have z : φ y=0 := image_eq_zero_of_notMem_tsupport (fun t=>hy (T.2.2 t))
    rw [z,zero_mul,zero_mul]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_same_buffer_full_written_H1
#print axioms EMClassification.Tod4.actualFilling_native_written_test_pass_to_same_physical_load_representative