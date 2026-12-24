import TOD4_S1_ACTUAL_WIDENED_FINITE_WORD_NATIVE_LENGTH_RECEIPT_R2
import TOD4_S1_ACTUAL_SAME_UNIT_LEGS_GLUE_CLOSED_WHOLE_PHYSICAL_LENGTH_LINE_R3

open Set Filter Function Metric MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def ActualS1NativeUnitLegProperty
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x)
    (ε : ℝ) (K : Set M) (c : ℝ→M) (d : ℝ) : Prop :=
  ∀ s∈Icc (0:ℝ) d,c s∈K ∧ ContinuousAt c s ∧
    ∀ q,c s∈(extChartAt STModel q).source→
      let b := (extChartAt STModel q)∘c
      ∃ u,HasDerivAt b u s ∧ H.originalAuxiliaryNullMetric V q (b s) u u=1 ∧
        let G := Tod4.actualS1WidenedObserverConeForm (chartB (coordTensor H.g q) (b s)) (writtenTime V q (b s)) ε
        G u u<0 ∧ G u (writtenTime V q (b s))<0

theorem actualS1_original_covered_by_subintervals_at_all_physical_times
    (t : ℕ→ℝ) (_M : Monotone t) (n : ℕ) (n0 : 0<n) :
    ∀ s∈Icc (t 0) (t n),∃ j<n,s∈Icc (t j) (t (j+1)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    intro s S
    by_cases L : s≤t n
    · by_cases N : n=0
      · subst n
        exact ⟨0,zero_lt_one,S⟩
      · obtain ⟨j,J,T⟩ := ih (Nat.pos_of_ne_zero N) s ⟨S.1,L⟩
        exact ⟨j,J.trans n.lt_succ_self,T⟩
    · exact ⟨n,n.lt_succ_self,(not_le.mp L).le,S.2⟩

set_option maxHeartbeats 1300000 in
/-- A genuinely finite family of original physical unit-speed legs
with matching endpoint events gives the actual registered word.
The length is the sum of their original auxiliary lengths, with
no matching-derivative premise or extra geometric reparametrization. -/
theorem ClassificationInput.actualS1_same_finite_original_unit_legs_produce_registered_physical_word
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x)
    (ε : ℝ) (K : Set M) (d : ℕ→ℝ) (D : ∀ j,0≤d j) (c : ℕ→ℝ→M)
    (n : ℕ) (n0 : 0<n)
    (legs : ∀ j<n,ActualS1NativeUnitLegProperty H V ε K (c j) (d j))
    (join : ∀ j,j+1<n→c j (d j)=c (j+1) 0) :
    ∃ W : ActualS1WidenedFiniteUnitWord H V ε K,
      W.t W.n=(∑ j∈Finset.range n,d j) ∧ W.curve 0=c 0 0 ∧ W.curve (W.t W.n)=c (n-1) (d (n-1)) := by
  let t := fun k=>∑ j∈Finset.range k,d j
  have t0 : t 0=0 := by simp [t]
  have ts (j : ℕ) : t (j+1)=t j+d j := Finset.sum_range_succ _ _
  have TM : Monotone t := monotone_nat_of_le_succ (fun j=>by rw [ts]; exact le_add_of_nonneg_right (D j))
  let a := fun j s=>c j (s-t j)
  have aj (j : ℕ) (J : j+1<n) : a j (t (j+1))=a (j+1) (t (j+1)) := by
    change c j (t (j+1)-t j)=c (j+1) (t (j+1)-t (j+1))
    rw [ts,add_sub_cancel_left,sub_self,join j J]
  obtain ⟨γ,HH⟩ := Tod4.actualS1_same_finite_physical_legs_glue_closed_unit_length_intervals t TM a n aj
  have al (j : ℕ) (s : ℝ) (S : s∈Icc (t j) (t (j+1))) :
      s-t j∈Icc (0:ℝ) (d j) := by
    refine ⟨sub_nonneg.mpr S.1,?_⟩
    rw [sub_le_iff_le_add]
    exact S.2.trans_eq (by rw [ts,add_comm])
  let W : ActualS1WidenedFiniteUnitWord H V ε K :=
    { n := n
      t := t
      mono := TM
      t0 := t0
      curve := γ
      inside := by
        intro s S
        have X : s∈Icc (t 0) (t n) := ⟨t0.symm ▸ S.1,S.2⟩
        obtain ⟨j,J,A⟩ := actualS1_original_covered_by_subintervals_at_all_physical_times t TM n n0 s X
        rw [HH j J A]
        exact (legs j J (s-t j) (al j s A)).1
      leg := by
        intro j J
        refine ⟨a j,(HH j J).symm,fun s S=>?_⟩
        have Cj := legs j J (s-t j) (al j s S)
        have A₀ : ContinuousAt (fun s : ℝ=>s-t j) s := continuous_id.continuousAt.sub continuousAt_const
        have Ca : ContinuousAt (a j) s := by
          change ContinuousAt ((c j) ∘ (fun z : ℝ=>z-t j)) s
          exact ContinuousAt.comp (g := c j) (f := fun z : ℝ=>z-t j) (x := s) Cj.2.1 A₀
        refine ⟨Ca,fun q Q=>?_⟩
        obtain ⟨u,D₀,X,L,G⟩ := Cj.2.2 q Q
        refine ⟨u,?_ ,X,L,G⟩
        change HasDerivAt (fun z=>(extChartAt STModel q) (c j (z-t j))) u s
        exact Tod4.actualS1_same_finite_leg_ordinary_velocity_under_prefix_shift
          ((extChartAt STModel q)∘c j) u (t j) s D₀ }
  refine ⟨W,rfl,?_,?_⟩
  · have x : (0:ℝ)∈Icc (t 0) (t (0+1)) := by
      rw [←t0]
      exact ⟨le_rfl,TM (Nat.zero_le _)⟩
    change γ 0=c 0 0
    rw [HH 0 n0 x]
    change c 0 (0-t 0)=c 0 0
    rw [t0,sub_zero]
  · have A : n-1+1=n := Nat.sub_add_cancel n0
    have J : n-1<n := Nat.sub_lt n0 zero_lt_one
    have M : t n∈Icc (t (n-1)) (t (n-1+1)) := ⟨TM (Nat.sub_le _ _),by rw [A]⟩
    change γ (t n)=c (n-1) (d (n-1))
    rw [HH (n-1) J M]
    change c (n-1) (t n-t (n-1))=_
    have J₁ : t n-t (n-1)=d (n-1) := by linarith only [congrArg t A,ts (n-1)]
    rw [J₁]

end
end EMClassification
#print axioms EMClassification.actualS1_original_covered_by_subintervals_at_all_physical_times
#print axioms EMClassification.ClassificationInput.actualS1_same_finite_original_unit_legs_produce_registered_physical_word

