import TOD4_S1_ACTUAL_ORIGINAL_FINITE_UNIT_LEGS_PRODUCE_SAME_LENGTH_WORD_R4

open Set Filter Function Metric MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The constant physical path has exactly zero length. -/
def actualS1_constantNativeUnitWord
    {H : ClassificationInput (M:=M) (S:=S)} {V : (x : M)→TVec x}
    (ε : ℝ) (K : Set M) (x : M) (X : x∈K) : ActualS1WidenedFiniteUnitWord H V ε K :=
  ⟨0,fun _=>0,fun _ _ _=>le_rfl,rfl,fun _=>x,fun _ _=>X,fun j J=>(Nat.not_lt_zero j J).elim⟩

set_option maxHeartbeats 1400000 in
/-- Concatenating the normalized physical tail preserves the old word
and adds exactly the new true auxiliary length, without requiring
matching tangent vectors at the physical junction. -/
theorem ActualS1WidenedFiniteUnitWord.actual_append_same_physical_native_unit_leg
    {H : ClassificationInput (M:=M) (S:=S)} {V : (x : M)→TVec x} {ε : ℝ} {K : Set M}
    (W : ActualS1WidenedFiniteUnitWord H V ε K) (c : ℝ→M) (d : ℝ) (d0 : 0≤d)
    (C : ActualS1NativeUnitLegProperty H V ε K c d) (X : W.curve (W.t W.n)=c 0) :
    ∃ W' : ActualS1WidenedFiniteUnitWord H V ε K,
      W'.t W'.n=W.t W.n+d ∧ W'.curve 0=W.curve 0 ∧ W'.curve (W'.t W'.n)=c d := by
  let l := W.t W.n
  have l0 : 0≤l := by
    change 0≤W.t W.n
    rw [←W.t0]
    exact W.mono (Nat.zero_le _)
  let τ := fun j : ℕ=>if j≤W.n then W.t j else l+d
  have old (j : ℕ) (J : j≤W.n) : τ j=W.t j := ite_eq_left J
  have new : τ (W.n+1)=l+d := ite_eq_right (Nat.not_succ_le_self W.n)
  have τ0 : τ 0=0 := (old 0 (Nat.zero_le _)).trans W.t0
  have τM : Monotone τ := by
    intro i j I
    by_cases J : j≤W.n
    · rw [old i (I.trans J),old j J]
      exact W.mono I
    · by_cases P : i≤W.n
      · rw [old i P,show τ j=l+d from ite_eq_right J]
        exact (W.mono P).trans (le_add_of_nonneg_right d0)
      · rw [show τ i=l+d from ite_eq_right P,show τ j=l+d from ite_eq_right J]
  let a := fun s : ℝ=>c (s-l)
  let b := fun s : ℝ=>if s≤l then W.curve s else a s
  have oldb (s : ℝ) (S : s≤l) : b s=W.curve s := ite_eq_left S
  have newb (s : ℝ) (S : l≤s) : b s=a s := by
    rcases lt_or_eq_of_le S with h|h
    · exact ite_eq_right h.not_ge
    · subst s
      change b l=c (l-l)
      rw [oldb l le_rfl,sub_self]
      exact X
  have dom (s : ℝ) (S : s∈Icc l (l+d)) : s-l∈Icc (0:ℝ) d :=
    ⟨sub_nonneg.mpr S.1,sub_le_iff_le_add.mpr (S.2.trans_eq (add_comm l d))⟩
  let R : ActualS1WidenedFiniteUnitWord H V ε K :=
    { n := W.n+1
      t := τ
      mono := τM
      t0 := τ0
      curve := b
      inside := by
        intro s S
        by_cases sl : s≤l
        · rw [oldb s sl]
          exact W.inside ⟨S.1,sl⟩
        · rw [newb s (le_of_not_ge sl)]
          exact (C (s-l) (dom s ⟨le_of_not_ge sl,by simpa only [new] using S.2⟩)).1
      leg := by
        intro j J
        by_cases jn : j<W.n
        · rw [old j jn.le,old (j+1) (Nat.succ_le_of_lt jn)]
          obtain ⟨v,E,V⟩ := W.leg j jn
          exact ⟨v,fun s S=>(E S).trans (oldb s (S.2.trans (W.mono (Nat.succ_le_of_lt jn)))).symm,V⟩
        · have jn' : j=W.n := by omega
          subst j
          rw [old W.n le_rfl,new]
          refine ⟨a,fun s S=>(newb s S.1).symm,fun s S=>?_⟩
          have Y := C (s-l) (dom s S)
          have A₀ : ContinuousAt (fun z : ℝ=>z-l) s := continuous_id.continuousAt.sub continuousAt_const
          have Ac : ContinuousAt a s := by
            change Tendsto (c∘(fun z : ℝ=>z-l)) (𝓝 s) (𝓝 (c (s-l)))
            exact Y.2.1.tendsto.comp A₀.tendsto
          refine ⟨Ac,fun q Q=>?_⟩
          obtain ⟨u,D,U,F,G⟩ := Y.2.2 q Q
          refine ⟨u,?_,U,F,G⟩
          change HasDerivAt (fun z=>(extChartAt STModel q) (c (z-l))) u s
          exact Tod4.actualS1_same_finite_leg_ordinary_velocity_under_prefix_shift
            ((extChartAt STModel q)∘c) u l s D }
  refine ⟨R,new,oldb 0 l0,?_⟩
  change b (τ (W.n+1))=c d
  rw [new,newb (l+d) (le_add_of_nonneg_right d0)]
  change c (l+d-l)=c d
  rw [add_sub_cancel_left]

end
end EMClassification
#print axioms EMClassification.actualS1_constantNativeUnitWord
#print axioms EMClassification.ActualS1WidenedFiniteUnitWord.actual_append_same_physical_native_unit_leg
