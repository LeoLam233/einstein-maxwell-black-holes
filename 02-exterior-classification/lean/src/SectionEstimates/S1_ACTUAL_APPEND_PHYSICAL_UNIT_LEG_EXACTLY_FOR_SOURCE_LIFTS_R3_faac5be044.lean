import TOD4_S1_ACTUAL_ORIGINAL_FINITE_UNIT_LEGS_PRODUCE_SAME_LENGTH_WORD_R4

open Set Filter Function Metric MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 1400000 in
/-- Concatenating the normalized physical tail preserves the old word
and adds exactly the new true auxiliary length, without requiring
matching tangent vectors at the physical junction. -/
theorem ActualS1WidenedFiniteUnitWord.actualS1_append_preserving_both_exact_physical_legs
    {H : ClassificationInput (M:=M) (S:=S)} {V : (x : M)→TVec x} {ε : ℝ} {K : Set M}
    (W : ActualS1WidenedFiniteUnitWord H V ε K) (c : ℝ→M) (d : ℝ) (d0 : 0≤d)
    (C : ActualS1NativeUnitLegProperty H V ε K c d) (X : W.curve (W.t W.n)=c 0) :
    ∃ W' : ActualS1WidenedFiniteUnitWord H V ε K,
      W'.t W'.n=W.t W.n+d ∧ W'.curve 0=W.curve 0 ∧ W'.curve (W'.t W'.n)=c d ∧
      W'.curve=(fun s=>if s≤W.t W.n then W.curve s else c (s-W.t W.n)) := by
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
  refine ⟨R,new,oldb 0 l0,?_,rfl⟩
  change b (τ (W.n+1))=c d
  rw [new,newb (l+d) (le_add_of_nonneg_right d0)]
  change c (l+d-l)=c d
  rw [add_sub_cancel_left]

/-- A continuous pasting of two original source paths at the
true junction. It applies to a metric thickening without
changing either path even if the projection is noninjective. -/
theorem actualS1_continuous_join_of_same_two_source_legs
    {Y : Type*} [TopologicalSpace Y] (l : ℝ) (a b : ℝ→Y)
    (ac : Continuous a) (bc : Continuous b) (J : a l=b 0) :
    Continuous (fun t=>if t≤l then a t else b (t-l)) := by
  let g := fun t : ℝ=>b (t-l)
  let f := fun t : ℝ=>if t≤l then a t else g t
  have gc : Continuous g := bc.comp (continuous_id.sub continuous_const)
  have gl : g l=a l := by
    change b (l-l)=a l
    rw [sub_self,←J]
  apply continuous_iff_continuousAt.mpr
  intro t
  rcases lt_trichotomy t l with h|h|h
  · apply ac.continuousAt.congr_of_eventuallyEq
    exact (show ∀ᶠ s in 𝓝 t,s<l from Iio_mem_nhds h).mono (fun s S=>ite_eq_left (show s<l from S).le)
  · subst t
    change Tendsto f (𝓝 l) (𝓝 (f l))
    have F : f l=a l := ite_eq_left le_rfl
    rw [F]
    intro U UN
    have A : ∀ᶠ t in 𝓝 l,a t∈U := ac.continuousAt.tendsto UN
    have B : ∀ᶠ t in 𝓝 l,g t∈U := gc.continuousAt.tendsto (by rwa [gl])
    change ∀ᶠ t in 𝓝 l,f t∈U
    filter_upwards [A,B] with t A B
    change (if t≤l then a t else g t)∈U
    split_ifs <;> assumption
  · apply gc.continuousAt.congr_of_eventuallyEq
    exact (show ∀ᶠ s in 𝓝 t,l<s from Ioi_mem_nhds h).mono (fun s S=>ite_eq_right (show l<s from S).not_ge)

end
end EMClassification
#print axioms EMClassification.ActualS1WidenedFiniteUnitWord.actualS1_append_preserving_both_exact_physical_legs
#print axioms EMClassification.actualS1_continuous_join_of_same_two_source_legs
