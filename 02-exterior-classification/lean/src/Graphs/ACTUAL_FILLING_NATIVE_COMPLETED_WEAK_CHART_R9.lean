import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_CORE_READ_R7
import TOD4_GRAPH_ACTUAL_FILLING_PHYSICAL_PROBE_PAIRINGS_R3
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_CORE_WEAK_DERIVATIVE_R2
import TOD4_GRAPH_ACTUAL_FILLING_COMPLETION_LOCAL_WEAK_R4

/-! Weak differentiation of the actual native graph completion.
The same finite weighted smooth derivatives are closed against
physical density-normalized tests. No compatibility of an
unrelated completed gradient is needed. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators ENNReal
noncomputable section
variable {B ι : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [IsManifold CutModel ∞ B] [MeasurableSpace B] [BorelSpace B] [T2Space B]
  [Nonempty B] [SecondCountableTopology B] [CompactSpace B] [Fintype ι]

omit [IsManifold CutModel ∞ B] [T2Space B] in
theorem actualFilling_native_completion_same_ordinary_weak_derivative
    (A : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume]
    (p : ι→B)
    (he : ∀ j,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart (p j)).symm (A.chart (p j)).target)
    (β : ι→B→ℝ) (βC : ∀ j,Continuous (β j))
    (βS : ∀ j,tsupport (β j)⊆(A.chart (p j)).source)
    (k : ι) (i : Ix3) (O : Opens SpaceModel) (Ot : (O:Set SpaceModel)⊆(A.chart (p k)).target)
    (b0 : ∀ y∈O,β k ((A.chart (p k)).symm y)≠0)
    (U : StationaryGraphCompleted
      (actualFillingNativeSmoothVariationalCore A.volume (fun j=>A.chart (p j)) he β βC βS)) :
    let D := actualFillingNativeSmoothVariationalCore A.volume (fun j=>A.chart (p j)) he β βC βS
    let e := A.chart (p k)
    TestedWeakDerivative (volume : Measure SpaceModel) O (endUnitAxis i)
      (fun y=>stationaryGraphCompleteScalar D U (e.symm y))
      (fun y=>((stationaryGraphCompleteGradient D U (e.symm y)) (k,i))/β k (e.symm y)) := by
  classical
  intro D e
  let μ := A.volume
  let b := β k ∘ e.symm
  let d := chartDirectional (endUnitAxis i)
  have bC : ContinuousOn b O :=
    ((βC k).comp_continuousOn e.continuousOn_symm).mono Ot
  let T := {φ : SpaceModel→ℝ // SmoothLocalTest O φ}
  have SX (φ : T) := actualFilling_physical_scalar_probe_reads_ordinary_test A (p k) (d φ.val)
    (φ.property.directional (endUnitAxis i)).1.continuous
    (φ.property.directional (endUnitAxis i)).2.1
    ((φ.property.directional (endUnitAxis i)).2.2.trans Ot)
  have VX (φ : T) := actualFilling_physical_gradient_probe_reads_ordinary_test A (p k) O Ot b φ.val
     bC b0 φ.property.1.continuous φ.property.2.1 φ.property.2.2 k i
  choose S SH using SX
  choose V VH using VX
  have C (φ : T) : ∀ w∈D,
      (∫ x,inner ℝ (S φ x) (stationaryGraphScalarRead w x) ∂μ)+
      (∫ x,inner ℝ (V φ x) (stationaryGraphGradientRead w x) ∂μ)=0 := by
    intro w hw
    obtain ⟨u,uS,_,uR,gR⟩ := actualFilling_native_core_reads_same_height
      μ (fun j=>A.chart (p j)) he β βC βS w hw
    let G := actualFillingWeightedGradient (fun j=>A.chart (p j)) β u
    have GC := actualFilling_same_weightedGradient_continuous
      (fun j=>A.chart (p j)) he β βC βS u uS
    have UEq : (∫ x,inner ℝ (S φ x) (stationaryGraphScalarRead w x) ∂μ)=
        ∫ x,inner ℝ (S φ x) (u x) ∂μ :=
      integral_congr_ae (uR.mono (fun x hx=>congrArg (fun r : ℝ=>inner ℝ (S φ x) r) hx))
    have GEq : (∫ x,inner ℝ (V φ x) (stationaryGraphGradientRead w x) ∂μ)=
        ∫ x,inner ℝ (V φ x) (G x) ∂μ :=
      integral_congr_ae (gR.mono (fun x hx=>congrArg (fun r=>inner ℝ (V φ x) r) hx))
    rw [UEq,GEq,SH φ u uS.continuous.measurable,VH φ G GC.measurable]
    have W := actualFilling_native_local_smooth_weak_derivative O (u ∘ e.symm)
      ((actualFilling_written_scalar_smooth_on_same_chart e (he k) u uS).mono Ot) (endUnitAxis i)
    have P : (∫ y,φ.val y * ((G (e.symm y)) (k,i) / b y)) =
        ∫ y,φ.val y * chartDirectional (endUnitAxis i) (u ∘ e.symm) y := by
      apply integral_congr_ae
      refine Eventually.of_forall (fun y=>?_)
      by_cases hy : y∈O
      · have src : e.symm y∈e.source := e.map_target (Ot hy)
        change φ.val y*(β k (e.symm y)*actualFillingChartGradient e u (e.symm y) i / b y)=_
        rw [actualFillingChartGradient,ite_eq_left src,e.right_inv (Ot hy)]
        change φ.val y*(b y*chartDirectional (endUnitAxis i) (u ∘ e.symm) y/b y)=_
        have nz : b y≠0 := b0 y hy
        rw [mul_div_cancel_left₀ _ nz]
      · have z : φ.val y=0 := image_eq_zero_of_notMem_tsupport (fun hs=>hy (φ.property.2.2 hs))
        change φ.val y*((G (e.symm y)) (k,i)/b y)=
          φ.val y*chartDirectional (endUnitAxis i) (u ∘ e.symm) y
        rw [z,zero_mul,zero_mul]
    rw [P,W φ.val φ.property]
    exact add_neg_cancel _
  exact actualFilling_L2_completion_reads_one_true_weak_chart_derivative μ volume O (endUnitAxis i)
    D U _ _ S V C
    (fun φ=>SH φ _ (Lp.stronglyMeasurable (stationaryGraphCompleteScalar D U)).measurable)
    (fun φ=>VH φ _ (Lp.stronglyMeasurable (stationaryGraphCompleteGradient D U)).measurable)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_completion_same_ordinary_weak_derivative