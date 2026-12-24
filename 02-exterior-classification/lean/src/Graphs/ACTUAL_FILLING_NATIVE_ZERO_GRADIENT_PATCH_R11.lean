import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_COMPLETED_WEAK_CHART_R9
import TOD4_GRAPH_ACTUAL_PHYSICAL_CHART_AE_FROM_GLOBAL
import TOD4_GRAPH_ACTUAL_FILLING_PHYSICAL_LOCAL_CONSTANT_R4

/-! The same completed physical gradient, when zero, forces the
original scalar to be a.e. locally constant on each actual
partition patch. Both restrictions use the same compact buffer. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford EMClassification.Tod3.SpinCompactness
open scoped Topology Manifold ContDiff BigOperators ENNReal
noncomputable section
variable {B ι : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [IsManifold CutModel ∞ B] [MeasurableSpace B] [BorelSpace B] [T2Space B]
  [Nonempty B] [SecondCountableTopology B] [CompactSpace B] [Fintype ι]

omit [IsManifold CutModel ∞ B] in
theorem actualFilling_native_zero_gradient_local_const_on_real_patch
    (A : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume] (p : ι→B)
    (he : ∀ j,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart (p j)).symm (A.chart (p j)).target)
    (β : ι→B→ℝ) (βC : ∀ j,Continuous (β j))
    (βS : ∀ j,tsupport (β j)⊆(A.chart (p j)).source)
    (k : ι) (x : B) (xs : x∈(A.chart (p k)).source)
    (O : Opens SpaceModel) (K : Set B)
    (Kc : IsCompact K) (Kn : K.Nonempty) (Ks : K⊆(A.chart (p k)).source)
    (OT : (O:Set SpaceModel)⊆(A.chart (p k)) '' K) (Ox : A.chart (p k) x∈O)
    (bZ : ∀ y∈O,β k ((A.chart (p k)).symm y)≠0)
    (U : StationaryGraphCompleted
      (actualFillingNativeSmoothVariationalCore A.volume (fun j=>A.chart (p j)) he β βC βS))
    (Z : stationaryGraphCompleteGradient
      (actualFillingNativeSmoothVariationalCore A.volume (fun j=>A.chart (p j)) he β βC βS) U=0) :
    ∃ S : Opens B,x∈S ∧ ∃ c : ℝ,
      (stationaryGraphCompleteScalar
        (actualFillingNativeSmoothVariationalCore A.volume (fun j=>A.chart (p j)) he β βC βS) U :
        B→ℝ)=ᵐ[A.volume.restrict S] (fun _=>c) := by
  let D := actualFillingNativeSmoothVariationalCore A.volume (fun j=>A.chart (p j)) he β βC βS
  let μ := A.volume
  let e := A.chart (p k)
  let f := stationaryGraphCompleteScalar D U
  let G := stationaryGraphCompleteGradient D U
  let L := actualSpaceCubeCL
  let Q := actualCubeImageOpen O O.isOpen
  have Oe : (O:Set SpaceModel)⊆e.target := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := OT hy
    exact e.map_source (Ks hz)
  have P := actualFilling_physical_compact_chart_memLp A (p k) K Kc Kn Ks
    (f : B→ℝ) 2 (Lp.memLp f)
  have P' := P.mono_measure (Measure.restrict_mono OT le_rfl)
  have Q' := actualFilling_native_cube_same_scalar_memLp O ((f : B→ℝ) ∘ e.symm) P'
  have K' : IsCompact (e '' K) := Kc.image_of_continuousOn (e.continuousOn.mono Ks)
  have L' : IsCompact (L '' (e '' K)) := K'.image L.continuous
  have QK : (Q:Set CubePoint)⊆L '' (e '' K) := fun y hy=>⟨L.symm y,OT hy,L.apply_symm_apply y⟩
  let _ : IsFiniteMeasure (cubeLebesgue.restrict Q) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono QK).trans_lt L'.measure_lt_top⟩
  have qI0 : IntegrableOn ((f : B→ℝ) ∘ e.symm ∘ L.symm) Q cubeLebesgue :=
    Q'.integrable (by norm_num : (1:ℝ≥0∞)≤2)
  have qI : LocallyIntegrableOn ((f : B→ℝ) ∘ e.symm ∘ L.symm) Q cubeLebesgue :=
    qI0.locallyIntegrableOn
  have gA : (G : B→ActualFillingGradientSlots ι)=ᵐ[μ] (fun _=>0) := by
    change G=0 at Z
    rw [Z]
    exact Lp.coeFn_zero _ _ _
  have E := actualFilling_physical_compact_chart_preserves_ae_eq A (p k) K Kc Kn Ks
    (G : B→ActualFillingGradientSlots ι) (fun _=>0) gA
  have EO : ((G : B→ActualFillingGradientSlots ι) ∘ e.symm)=ᵐ[(volume : Measure SpaceModel).restrict O]
    (fun _=>0) := by
    exact E.filter_mono (Measure.absolutelyContinuous_of_le (Measure.restrict_mono OT le_rfl)).ae_le
  have d0 (i : Ix3) : TestedWeakDerivative volume O (endUnitAxis i) ((f : B→ℝ) ∘ e.symm) (fun _=>0) := by
    intro φ hφ
    have H := actualFilling_native_completion_same_ordinary_weak_derivative A p he β βC βS k i O Oe bZ U
    have Hφ := H φ hφ
    have W : (∫ y, φ y * ((G (e.symm y)) (k,i) / β k (e.symm y))) = 0 := by
      rw [←integral_zero (μ:=(volume : Measure SpaceModel)) (G:=ℝ)]
      apply integral_congr_ae
      filter_upwards [(ae_restrict_iff' O.isOpen.measurableSet).mp EO] with y Y
      change φ y*((G (e.symm y)) (k,i)/β k (e.symm y))=0
      by_cases hy : y∈O
      · have g := Y hy
        change G (e.symm y) = 0 at g
        rw [g]
        simp
      · rw [image_eq_zero_of_notMem_tsupport (fun hs=>hy (hφ.2.2 hs)),zero_mul]
    change (∫ y,φ y*((G (e.symm y)) (k,i)/β k (e.symm y)))=
      -(∫ y,chartDirectional (endUnitAxis i) φ y * f (e.symm y)) at Hφ
    rw [W] at Hφ
    simpa only [mul_zero,integral_zero,Function.comp_def] using Hφ
  exact actualFilling_physical_chart_weak_zero_reads_same_local_constant A (p k) x xs O Oe Ox
    (f : B→ℝ) (Lp.stronglyMeasurable f).measurable P' qI d0

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_zero_gradient_local_const_on_real_patch