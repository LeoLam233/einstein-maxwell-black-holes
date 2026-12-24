import TOD4_S1_ACTUAL_WIDENED_FINITE_WORD_NATIVE_AE_JETS_AT_TRUE_SPLICE_R3
import TOD4_S1_ACTUAL_COMPACT_UNIT_OBSERVATION_WHOLE_FINITE_WORD_SPEED_R4
import TOD4_S1_ACTUAL_SAME_UNIT_LEGS_GLUE_CLOSED_WHOLE_PHYSICAL_LENGTH_LINE_R3

open Set Filter Function Metric MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- One actual auxiliary-length parametrized finite physical word.
Its native closed legs may have unrelated derivatives at a join,
but the two actual endpoint events coincide there. -/
structure ActualS1WidenedFiniteUnitWord
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x)
    (ε : ℝ) (K : Set M) where
  n : ℕ
  t : ℕ→ℝ
  mono : Monotone t
  t0 : t 0=0
  curve : ℝ→M
  inside : MapsTo curve (Icc 0 (t n)) K
  leg : ∀ j<n,∃ a : ℝ→M,EqOn a curve (Icc (t j) (t (j+1))) ∧
    ∀ s∈Icc (t j) (t (j+1)),ContinuousAt a s ∧
    ∀ p,a s∈(extChartAt STModel p).source→
      let b := (extChartAt STModel p)∘a
      ∃ u,HasDerivAt b u s ∧ H.originalAuxiliaryNullMetric V p (b s) u u=1 ∧
        let B := Tod4.actualS1WidenedObserverConeForm (chartB (coordTensor H.g p) (b s)) (writtenTime V p (b s)) ε
        B u u<0 ∧ B u (writtenTime V p (b s))<0

theorem ActualS1WidenedFiniteUnitWord.same_physical_unit_word_observation_and_ae
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {H : ClassificationInput (M:=M) (S:=S)} {V : (x : M)→TVec x}
    (VS : ∀ j y,y∈(extChartAt STModel j).target→ContDiffAt ℝ ∞ (writtenTime V j) y)
    (K : Set M) (KC : IsCompact K) (KT : ∀ x∈K,H.g x (V x) (V x)<0)
    (F : M→Y) (FS : ∀ p,ContDiffOn ℝ ∞ (F∘(extChartAt STModel p).symm) (extChartAt STModel p).target) :
    ∃ C : NNReal,∀ ε (W : ActualS1WidenedFiniteUnitWord H V ε K),
      LipschitzOnWith C (F∘W.curve) (Icc (0:ℝ) (W.t W.n)) ∧
      ∀ᵐ s ∂(volume : Measure ℝ),s∈Ioo (0:ℝ) (W.t W.n)→
        ∀ p,W.curve s∈(extChartAt STModel p).source→
          let b := (extChartAt STModel p)∘W.curve
          let u := deriv b s
          DifferentiableAt ℝ b s ∧ H.originalAuxiliaryNullMetric V p (b s) u u=1 ∧
            let B := Tod4.actualS1WidenedObserverConeForm (chartB (coordTensor H.g p) (b s)) (writtenTime V p (b s)) ε
            B u u<0 ∧ B u (writtenTime V p (b s))<0 := by
  obtain ⟨Z,ZL⟩ := H.actualS1_same_compact_finite_unit_word_has_one_observation_Lipschitz_constant V VS K KC KT F FS
  refine ⟨Z,fun ε W=>⟨?_,?_⟩⟩
  · rw [←W.t0]
    apply ZL W.curve W.t W.mono W.n
    intro j J
    obtain ⟨x,E,A⟩ := W.leg j J
    refine ⟨x,E.symm,fun s S=>⟨?_,(A s S).1,?_⟩⟩
    · have T : s∈Icc 0 (W.t W.n) := ⟨by rw [←W.t0]; exact (W.mono (Nat.zero_le j)).trans S.1,
        S.2.trans (W.mono (Nat.succ_le_of_lt J))⟩
      rw [E S]
      exact W.inside T
    · intro p P
      obtain ⟨u,D,A,_,_⟩ := (A s S).2 p P
      exact ⟨u,D,A⟩
  · have D := H.actualS1_actual_compact_widened_unit_word_has_native_ae_jet V ε W.curve W.t W.n
      (fun j J=>by
        obtain ⟨a,E,A⟩ := W.leg j J
        exact ⟨a,E,fun s S=>(A s ⟨S.1.le,S.2.le⟩).2⟩)
    simpa only [W.t0] using D

end
end EMClassification
#print axioms EMClassification.ActualS1WidenedFiniteUnitWord.same_physical_unit_word_observation_and_ae

