import TOD4_S1_ACTUAL_ONE_NATIVE_WIDER_ARC_PRODUCES_EXACT_ORIGINAL_UNIT_LEG
import TOD4_S1_ACTUAL_ORIGINAL_FINITE_UNIT_LEGS_PRODUCE_SAME_LENGTH_WORD_R4

open Set Filter Function Metric MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- One actual piece of the future timelike wider path used in the
temporal length supremum. Different pieces can have different native
charts and closed auxiliary-time lengths. -/
structure ActualS1NativeRegularWiderPiece
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x)
    (ε : ℝ) (K : Set M) where
  p : M
  U : Set GeodesicState
  a : Tod4.ActualS1TemporalWrittenPiece U
  inside : ∀ t∈Icc (0:ℝ) 1,a.x t∈(extChartAt STModel p).target ∧ (extChartAt STModel p).symm (a.x t)∈K
  positive : ∀ t∈Icc (0:ℝ) 1,0<H.originalAuxiliaryNullMetric V p (a.x t) (a.v t) (a.v t)
  density : ContinuousOn (fun t=>Real.sqrt (H.originalAuxiliaryNullMetric V p (a.x t) (a.v t) (a.v t))) (Icc (0:ℝ) 1)
  future : ∀ t∈Icc (0:ℝ) 1,
    let G := Tod4.actualS1WidenedObserverConeForm (chartB (coordTensor H.g p) (a.x t)) (writtenTime V p (a.x t)) ε
    G (a.v t) (a.v t)<0 ∧ G (a.v t) (writtenTime V p (a.x t))<0

namespace ActualS1NativeRegularWiderPiece
variable {H : ClassificationInput (M:=M) (S:=S)} {V : (x : M)→TVec x} {ε : ℝ} {K : Set M}

def event (A : ActualS1NativeRegularWiderPiece H V ε K) (t : ℝ) : M :=
  (extChartAt STModel A.p).symm (A.a.x t)

def trueLength (A : ActualS1NativeRegularWiderPiece H V ε K) : ℝ :=
  A.a.length (fun z=>Real.sqrt (H.originalAuxiliaryNullMetric V A.p z.1 z.2 z.2))

theorem exists_same_physical_unit_leg (A : ActualS1NativeRegularWiderPiece H V ε K) :
    ∃ c : ℝ→M,0≤A.trueLength ∧ c 0=A.event 0 ∧ c A.trueLength=A.event 1 ∧
      ActualS1NativeUnitLegProperty H V ε K c A.trueLength :=
  H.actualS1_same_native_regular_wider_piece_has_exact_physical_unit_leg V A.p K ε A.a
    A.inside A.positive A.density A.future
end ActualS1NativeRegularWiderPiece

set_option maxHeartbeats 1200000 in
/-- No normalization premise accompanies a finite native piecewise
timelike path: its own regular pieces produce the registered physical
word, with the same events and original sum of lengths. The larger
compact carrier can be registered without losing the smaller carrier. -/
theorem ClassificationInput.actualS1_finite_native_wider_pieces_produce_same_physical_length_and_events
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x) (ε : ℝ)
    (Z K : Set M) (ZK : Z⊆K) (n : ℕ) (n0 : 0<n)
    (A : Fin n→ActualS1NativeRegularWiderPiece H V ε Z)
    (join : ∀ j (J : j+1<n),(A ⟨j,lt_trans (Nat.lt_succ_self j) J⟩).event 1=(A ⟨j+1,J⟩).event 0) :
    ∃ W : ActualS1WidenedFiniteUnitWord H V ε K,
      MapsTo W.curve (Icc (0:ℝ) (W.t W.n)) Z ∧
      W.t W.n=(∑ j : Fin n,(A j).trueLength) ∧ W.curve 0=(A ⟨0,n0⟩).event 0 ∧
      W.curve (W.t W.n)=(A ⟨n-1,Nat.sub_lt n0 zero_lt_one⟩).event 1 := by
  classical
  choose c C using fun i=>(A i).exists_same_physical_unit_leg
  let d := fun j : ℕ=>if h:j<n then (A ⟨j,h⟩).trueLength else 0
  let b := fun j : ℕ=>if h:j<n then c ⟨j,h⟩ else fun _=>(A ⟨0,n0⟩).event 0
  have d0 (j : ℕ) : 0≤d j := by
    by_cases J : j<n
    · simpa only [d,dite_eq_left J] using (C ⟨j,J⟩).1
    · simp only [d,dite_eq_right J,le_refl]
  have leg (j : ℕ) (J : j<n) : ActualS1NativeUnitLegProperty H V ε Z (b j) (d j) := by
    simpa only [b,d,dite_eq_left J] using (C ⟨j,J⟩).2.2.2
  have bjoin (j : ℕ) (J : j+1<n) : b j (d j)=b (j+1) 0 := by
    have jn := lt_trans (Nat.lt_succ_self j) J
    simp only [b,d,dite_eq_left jn,dite_eq_left J]
    exact (C ⟨j,jn⟩).2.2.1.trans ((join j J).trans (C ⟨j+1,J⟩).2.1.symm)
  obtain ⟨w,L,E₀,E₁⟩ := H.actualS1_same_finite_original_unit_legs_produce_registered_physical_word V ε Z d d0 b n n0 leg bjoin
  let W : ActualS1WidenedFiniteUnitWord H V ε K :=
    ⟨w.n,w.t,w.mono,w.t0,w.curve,(fun _ T=>ZK (w.inside T)),w.leg⟩
  refine ⟨W,w.inside,?_,?_,?_⟩
  · change w.t w.n=_
    rw [L,←Fin.sum_univ_eq_sum_range d]
    apply Finset.sum_congr rfl
    intro j _
    simp only [d,dite_eq_left j.isLt]
  · change w.curve 0=_
    rw [E₀]
    simpa only [b,dite_eq_left n0] using (C ⟨0,n0⟩).2.1
  · change w.curve (w.t w.n)=_
    rw [E₁]
    have J := Nat.sub_lt n0 zero_lt_one
    simpa only [b,d,dite_eq_left J] using (C ⟨n-1,J⟩).2.2.1

end
end EMClassification
#print axioms EMClassification.ActualS1NativeRegularWiderPiece.exists_same_physical_unit_leg
#print axioms EMClassification.ClassificationInput.actualS1_finite_native_wider_pieces_produce_same_physical_length_and_events
