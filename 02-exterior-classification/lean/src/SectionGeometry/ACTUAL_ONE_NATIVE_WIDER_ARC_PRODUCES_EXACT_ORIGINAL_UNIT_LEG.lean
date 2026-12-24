import TOD4_S1_ACTUAL_WRITTEN_UNIT_WIDER_JET_IS_SAME_PHYSICAL_LEG
import TOD4_S1_ACTUAL_TEMPORAL_TRUE_WRITTEN_WORD_LENGTH_R5

open Set Filter Function Metric MeasureTheory
open scoped Topology Manifold ContDiff Interval
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- A true regular wider arc in one native chart becomes a
physical unit leg of precisely its same auxiliary length,
with both actual endpoints and every original chart jet. -/
theorem ClassificationInput.actualS1_same_native_regular_wider_piece_has_exact_physical_unit_leg
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x)
    (p : M) (K : Set M) (ε : ℝ) {U : Set GeodesicState}
    (a : Tod4.ActualS1TemporalWrittenPiece U)
    (inK : ∀ t∈Icc (0:ℝ) 1,a.x t∈(extChartAt STModel p).target ∧ (extChartAt STModel p).symm (a.x t)∈K)
    (Q : ∀ t∈Icc (0:ℝ) 1,0<H.originalAuxiliaryNullMetric V p (a.x t) (a.v t) (a.v t))
    (A : ContinuousOn (fun t=>Real.sqrt (H.originalAuxiliaryNullMetric V p (a.x t) (a.v t) (a.v t))) (Icc (0:ℝ) 1))
    (F : ∀ t∈Icc (0:ℝ) 1,
      let G := Tod4.actualS1WidenedObserverConeForm (chartB (coordTensor H.g p) (a.x t)) (writtenTime V p (a.x t)) ε
      G (a.v t) (a.v t)<0 ∧ G (a.v t) (writtenTime V p (a.x t))<0) :
    let L := a.length (fun z=>Real.sqrt (H.originalAuxiliaryNullMetric V p z.1 z.2 z.2))
    ∃ c : ℝ→M,0≤L ∧ c 0=(extChartAt STModel p).symm (a.x 0) ∧
      c L=(extChartAt STModel p).symm (a.x 1) ∧
      ∀ s∈Icc (0:ℝ) L,c s∈K ∧ ContinuousAt c s ∧
        ∀ q,c s∈(extChartAt STModel q).source→
          let b := (extChartAt STModel q)∘c
          ∃ u,HasDerivAt b u s ∧ H.originalAuxiliaryNullMetric V q (b s) u u=1 ∧
            let G := Tod4.actualS1WidenedObserverConeForm (chartB (coordTensor H.g q) (b s)) (writtenTime V q (b s)) ε
            G u u<0 ∧ G u (writtenTime V q (b s))<0 := by
  intro L
  let W := writtenTime V p
  let e := extChartAt STModel p
  have L0 : 0≤L := by
    unfold L Tod4.ActualS1TemporalWrittenPiece.length
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact integral_nonneg (fun _=>Real.sqrt_nonneg _)
  obtain ⟨b,u,b₀,b₁,_BC,range,J⟩ :=
    Tod4.actualS1_same_native_widened_timelike_piece_has_original_unit_speed
      (chartB (coordTensor H.g p)) (W∘a.x) a.x a.v W 0 1 ε zero_le_one
      (fun _ _=>rfl) a.jet A Q F
  let c := e.symm∘b
  refine ⟨c,L0,congrArg e.symm b₀,congrArg e.symm b₁,fun s S=>?_⟩
  obtain ⟨r,R,E⟩ := range S
  have P := inK r R
  have bT : b s∈e.target := E ▸ P.1
  have cK : c s∈K := by
    change e.symm (b s)∈K
    rw [←E]
    exact P.2
  obtain ⟨D,U,F,W⟩ := J s S
  exact ⟨cK,H.actualS1_same_written_wider_unit_jet_lifts_to_physical_native_leg V p b s (u s) ε
    bT D U ⟨F,W⟩⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_native_regular_wider_piece_has_exact_physical_unit_leg

