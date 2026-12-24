import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_SAME_CLASSICAL_DIVERGENCE_R3
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_FULL_CHART_H1
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_SAME_SMOOTH_SOLUTION_R3

/-! The unique smooth representative produced by the true
native weak inverse solves precisely the original physical
linearized divergence in every chosen quantitative chart.
The scalar forcing and coefficient density have the same
meaning as in the actual compact filling operator. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Matrix
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators ENNReal
noncomputable section
variable {B ι : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [T2Space B] [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B]
  [CompactSpace B] [Fintype ι]

set_option maxHeartbeats 1500000 in
theorem actualFilling_native_smooth_physical_solution_original_classical_on_buffer
    (A : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume]
    (p : ι→B) (he : ∀ j,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart (p j)).symm (A.chart (p j)).target)
    (β : ι→B→ℝ) (βC : ∀ j,Continuous (β j)) (βS : ∀ j,tsupport (β j)⊆(A.chart (p j)).source)
    (k : ι) (K : Set B) (Kc : IsCompact K) (Kn : K.Nonempty) (Ks : K⊆(A.chart (p k)).source)
    (O : Opens SpaceModel) (OK : (O:Set SpaceModel)⊆(A.chart (p k)) '' K)
    (δ : ℝ) (δ₀ : 0<δ) (bl : ∀ y∈O,δ≤|β k ((A.chart (p k)).symm y)|)
    (c : Ix3→Ix3→SpaceModel→ℝ) (cC : ∀ i j,ContDiffOn ℝ ∞ (c i j) O)
    (F f q : B→ℝ) (FC : ContMDiff CutModel 𝓘(ℝ) ∞ F) (qC : ContMDiff CutModel 𝓘(ℝ) ∞ q)
    (sameF : f=ᵐ[A.volume] F)
    (U : StationaryGraphCompleted
      (actualFillingNativeSmoothVariationalCore A.volume (fun j=>A.chart (p j)) he β βC βS))
    (sameQ : q=ᵐ[A.volume]
      (stationaryGraphCompleteScalar (actualFillingNativeSmoothVariationalCore A.volume
        (fun j=>A.chart (p j)) he β βC βS) U : B→ℝ)) :
    let μ := A.volume
    let e := A.chart (p k)
    let D := actualFillingNativeSmoothVariationalCore μ (fun j=>A.chart (p j)) he β βC βS
    let g := fun j y=>stationaryGraphCompleteGradient D U (e.symm y) (k,j)/β k (e.symm y)
    (∀ φ,SmoothLocalTest O φ→
      (∫ y,∑ j : Ix3,∑ i : Ix3,(c i j y*chartDirectional (endUnitAxis i) φ y)*g j y)=
        -(∫ y,φ y*(actualHorizontalChartDensity (A.metric (p k)) y*f (e.symm y)))) →
    ∀ y∈O,∑ i : Ix3,∑ j : Ix3,chartDirectional (endUnitAxis i)
      (fun z=>c i j z*chartDirectional (endUnitAxis j) (q∘e.symm) z) y=
        actualHorizontalChartDensity (A.metric (p k)) y*F (e.symm y) := by
  intro μ e D g weak
  let u := (stationaryGraphCompleteScalar D U : B→ℝ)∘e.symm
  let fPhys := fun y=>actualHorizontalChartDensity (A.metric (p k)) y*F (e.symm y)
  have Ot : (O:Set SpaceModel)⊆e.target := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := OK hy
    exact e.map_source (Ks hx)
  have rC : ContDiffOn ℝ ∞ (actualHorizontalChartDensity (A.metric (p k))) e.target :=
    (actualMatrix_det_contDiffOn e.target (A.metric (p k)) (A.metricSmooth (p k))).sqrt
      (fun y hy=>(A.metricPositive (p k) y hy).ne')
  have fC : ContinuousOn fPhys O :=
    ((rC.mul (actualFilling_written_scalar_smooth_on_same_chart e (he k) F FC)).mono Ot).continuousOn
  have Qc := (actualFilling_written_scalar_smooth_on_same_chart e (he k) q qC).mono Ot
  have H := actualFilling_physical_compact_chart_preserves_ae_eq A (p k) K Kc Kn Ks
    q (stationaryGraphCompleteScalar D U) sameQ
  have mo : (volume : Measure SpaceModel).restrict O≤volume.restrict (e '' K) :=
    Measure.restrict_mono OK le_rfl
  have equiv : q∘e.symm=ᵐ[(volume : Measure SpaceModel).restrict O] u :=
    H.filter_mono (Measure.absolutelyContinuous_of_le mo).ae_le
  obtain ⟨finite,_,gLp,du⟩ :=
    actualFilling_native_same_buffer_full_written_H1 A p he β βC βS k K Kc Kn Ks O OK δ δ₀ bl U
  let _ : IsFiniteMeasure ((volume : Measure SpaceModel).restrict O) := finite
  have gI (i : Ix3) : LocallyIntegrableOn (g i) O volume := by
    have h : IntegrableOn (g i) O volume := (gLp i).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    exact h.locallyIntegrableOn
  have E (φ : SpaceModel→ℝ) (T : SmoothLocalTest O φ) :
      (∫ y,∑ j : Ix3,∑ i : Ix3,(c i j y*chartDirectional (endUnitAxis i) φ y)*g j y)=
        -(∫ y,φ y*fPhys y) := by
    rw [weak φ T,actualFilling_native_written_test_pass_to_same_physical_load_representative
      A (p k) K Kc Kn Ks O OK f F sameF φ T]
  exact actualFilling_native_smooth_representative_has_same_classical_divergence O c cC
    u (q∘e.symm) fPhys g Qc fC equiv du gI E

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_smooth_physical_solution_original_classical_on_buffer