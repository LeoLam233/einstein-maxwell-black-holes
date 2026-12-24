import TOD4_GRAPH_ACTUAL_FILLING_PHYSICAL_TEST_L2_R3

/-! The two tested weak-derivative probes live on the native physical
measure. Their ordinary-coordinate readbacks are the unweighted
scalar and the same finite Hilbert gradient slot divided only
where its physical partition weight is nonzero. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open EMClassification.Tod3.SpinClifford
open scoped Topology BigOperators ENNReal
noncomputable section
variable {B : Type*} [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]
  [Nonempty B] [SecondCountableTopology B]

theorem actualFilling_physical_scalar_probe_reads_ordinary_test
    (A : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume]
    (p : B) (φ : SpaceModel→ℝ) (φC : Continuous φ) (φK : HasCompactSupport φ)
    (φS : tsupport φ⊆(A.chart p).target) :
    ∃ S : Lp ℝ 2 A.volume,∀ w : B→ℝ,Measurable w→
      (∫ x,inner ℝ (S x) (w x) ∂A.volume)=∫ y,φ y*w ((A.chart p).symm y) := by
  let J := actualFillingPhysicalChartTest A p φ
  let L : MemLp J 2 A.volume := actualFilling_physical_compact_probe_memLp A p φ φC φK φS
  refine ⟨L.toLp J,fun w W=>?_⟩
  trans ∫ x,J x*w x ∂A.volume
  · apply integral_congr_ae
    filter_upwards [L.coeFn_toLp] with x hx
    rw [hx,Real.inner_apply]
  · exact actualFilling_physical_chart_test_pairing A p φ φC φS w W

theorem actualFilling_physical_gradient_probe_reads_ordinary_test
    {ι : Type*} [Fintype ι] (A : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume]
    (p : B) (O : Opens SpaceModel) (Ot : (O:Set SpaceModel)⊆(A.chart p).target)
    (b φ : SpaceModel→ℝ) (bC : ContinuousOn b O) (b0 : ∀ y∈O,b y≠0)
    (φC : Continuous φ) (φK : HasCompactSupport φ) (φS : tsupport φ⊆O) (k : ι) (i : Ix3) :
    ∃ V : Lp (ActualFillingGradientSlots ι) 2 A.volume,
      ∀ W : B→ActualFillingGradientSlots ι,Measurable W →
      (∫ x,inner ℝ (V x) (W x) ∂A.volume)=
        ∫ y,φ y * ((W ((A.chart p).symm y)) (k,i) / b y) := by
  classical
  let e := A.chart p
  let q := actualFillingSplitWeightTest (O:Set SpaceModel) b φ
  obtain ⟨qC,qS,_⟩ := actualFilling_test_divides_local_nonvanishing_weight O O.isOpen b φ bC b0 φC φS
  have qK : HasCompactSupport q := φK.of_isClosed_subset (isClosed_tsupport _) qS
  have qt : tsupport q⊆e.target := qS.trans (φS.trans Ot)
  let J := actualFillingPhysicalChartTest A p q
  let V := fun x=>actualFillingSingleProbe k i (J x)
  let JV : MemLp V 2 A.volume := actualFilling_physical_single_probe_memLp A p q k i
     (actualFilling_physical_compact_probe_memLp A p q qC qK qt)
  refine ⟨JV.toLp V,fun W WM=>?_⟩
  let W0 := fun x=>W x (k,i)
  have WM0 : Measurable W0 := (EuclideanSpace.proj (k,i)).continuous.measurable.comp WM
  trans ∫ x,J x*W0 x ∂A.volume
  · apply integral_congr_ae
    filter_upwards [JV.coeFn_toLp] with x hx
    rw [hx]
    exact actualFilling_single_probe_reads_slot k i (J x) (W x)
  · rw [actualFilling_physical_chart_test_pairing A p q qC qt W0 WM0]
    apply integral_congr_ae
    refine Eventually.of_forall (fun y=>?_)
    change q y*W0 (e.symm y)=φ y*(W0 (e.symm y)/b y)
    by_cases hy : y∈O
    · rw [show q y=φ y/b y from piecewise_eq_of_mem _ _ _ hy]
      ring
    · have hp : φ y=0 := image_eq_zero_of_notMem_tsupport (fun h=>hy (φS h))
      rw [show q y=0 from piecewise_eq_of_notMem _ _ _ hy,hp,zero_mul,zero_mul]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_physical_scalar_probe_reads_ordinary_test
#print axioms EMClassification.Tod4.actualFilling_physical_gradient_probe_reads_ordinary_test