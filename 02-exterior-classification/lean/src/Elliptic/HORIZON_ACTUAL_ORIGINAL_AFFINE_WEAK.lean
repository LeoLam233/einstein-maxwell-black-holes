import TOD6_ACTUAL_HORIZON_SAME_BOX_APPENDIX_WEAK_R2
import TOD4_GRAPH_APPENDIX_ACTUAL_MATERIAL_C1_H2_READ

/-! The physical lower graph's actual signed weak area law
is exactly the affine divergence equation in the same b,
rows, covectors and ambient metric. -/
namespace EMClassification
open Set Filter Function MeasureTheory Metric TopologicalSpace Tod4 Matrix
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators Manifold ContDiff ENNReal
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
attribute [local instance] actualPathCoverTopology

namespace ClassificationInput.ActualHorizonGraphBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M} {V : Set M}

theorem actual_box_original_affine_rows_weak (D : H.ActualHorizonGraphBox p V)
    (hZero : ∀ φ : M→ℝ,ContMDiff STModel 𝓘(ℝ) ∞ φ→HasCompactSupport φ→tsupport φ⊆V→
      H.actualNullAreaDistribution (chronoPast H.g H.timeDirection H.saturatedEnd) φ=0) :
    let G := nullFluxBoxMetric (coordTensor H.g p) (extChartAt STModel p p) D.L
    let A : SpaceModel→Matrix Ix3 Ix3 ℝ := fun x i j=>horizonPhysicalGraphA G x i (D.b x) j
    let C := fun i x=>horizonPhysicalGraphC G x i (D.b x)
    ∃ r>0,∀ φ : SpaceModel→ℝ,SmoothLocalTest ⟨ball 0 r,isOpen_ball⟩ φ→
      (∫ x,stationaryGraphWeakIntegrand (fun y i=>(∑ j : Ix3,A y i j*
        fderiv ℝ D.b y (endUnitAxis j))+C i y) (fun _=>0) φ x)=0 := by
  intro G A C
  obtain ⟨r,hr,T⟩ := D.actual_box_appendix_weak hZero
  refine ⟨r,hr,fun φ hφ=>?_⟩
  have W := T φ hφ.1 hφ.2.2
  simp only [stationaryGraphWeakIntegrand,zero_mul,add_zero]
  simpa only [horizon_appendix_actual_flux_reads_same,←horizon_appendix_axis_same,A,C] using W

end ClassificationInput.ActualHorizonGraphBox
end
end EMClassification

#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.actual_box_original_affine_rows_weak
