import C30RTod5TheActualPairedEndShellsGenerateOneRegisteredPhysicalFillingR3

namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false

variable {B E I T N : Type*} [TopologicalSpace B] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype N] {d : B→ℝ}

inductive C30RTod5ActualFillRoomIndex (I T : Type*) where
  | original (a : Bool×I)
  | switch (j : T) (a : Bool×I)
  | cap (j : T)

/-- The actual finitely marked ends of a single physical truncation
provide the shells. The outer bounds of closed deep pieces are
chosen strictly inside the existing true product collars; the
terminal chart itself carries the end mark. In particular charts
on different components cannot be silently changed into each other. -/
structure C30RTod5ActualSameTruncationShellRoster
    (A : ActualFillingOriginalInteriorAndTerminalCharts d I T E)
    (L : (ℝ×E)≃L[ℝ]SpaceModel) (N : Type*) where
  side : N→Set B
  sideOpen : ∀ l,IsOpen (side l)
  sideDisjoint : Pairwise (fun i j=>Disjoint (side i) (side j))
  lo : N→ℝ
  hi : N→ℝ
  hiOpen : N→ℝ
  loPositive : ∀ l,0<lo l
  loLtHi : ∀ l,lo l<hi l
  hiLtOpen : ∀ l,hi l<hiOpen l
  nativeClosed : ∀ l,IsClosed {x : B|x∈side l ∧ d x≤hi l}
  allJoins : ∀ x : B,d x=0→∃ l,x∈side l
  label : T→N
  nativeRoom : ∀ l (x : B),x∈side l→d x<hiOpen l→∃ j,label j=l∧x∈(A.terminal j).source

namespace C30RTod5ActualSameTruncationShellRoster

variable {A : ActualFillingOriginalInteriorAndTerminalCharts d I T E} {L : (ℝ×E)≃L[ℝ]SpaceModel}

def physicalHome : C30RTod5ActualFillRoomIndex I T→ActualFillingWrittenDoubleIndex I T
  | .original a => .inl a
  | .switch j _ => .inr j
  | .cap j => .inr j

def oldHome (a₀ : Bool×I) : C30RTod5ActualFillRoomIndex I T→Bool×I
  | .original a => a
  | .switch _ a => a
  | .cap _ => a₀

def physicalKind (W : C30RTod5ActualSameTruncationShellRoster A L N) :
    C30RTod5ActualFillRoomIndex I T→ActualC30RNativeFillKind N
  | .original _ => .original
  | .switch j _ => .switch (W.label j)
  | .cap j => .cap (W.label j)

def terminalHome (j₀ : T) : C30RTod5ActualFillRoomIndex I T→T
  | .original _ => j₀
  | .switch j _ => j
  | .cap j => j

def baseClosed (W : C30RTod5ActualSameTruncationShellRoster A L N) : Set B :=
  ⋃ l,{x : B|x∈W.side l ∧ d x≤W.hi l}

def physicalRoom (W : C30RTod5ActualSameTruncationShellRoster A L N) :
    C30RTod5ActualFillRoomIndex I T→Set (ActualFillingDouble d)
  | .original a =>
      ((A.closedWrittenDoubleCover.repackNative L).chart (.inl a)).source ∩ {x|x.val.2∉W.baseClosed}
  | .switch j a =>
      ((A.closedWrittenDoubleCover.repackNative L).chart (.inr j)).source ∩
      (((A.closedWrittenDoubleCover.repackNative L).chart (.inl a)).source ∩
        {x|x.val.2∈W.side (W.label j) ∧ W.lo (W.label j)/2<d x.val.2 ∧ d x.val.2<W.hiOpen (W.label j)})
  | .cap j =>
      ((A.closedWrittenDoubleCover.repackNative L).chart (.inr j)).source ∩
        {x|x.val.2∈W.side (W.label j) ∧ d x.val.2<W.lo (W.label j)}

theorem physicalRoom_open (W : C30RTod5ActualSameTruncationShellRoster A L N)
    (j : C30RTod5ActualFillRoomIndex I T) : IsOpen (W.physicalRoom j) := by
  let C := A.closedWrittenDoubleCover.repackNative L
  let π (x : ActualFillingDouble d) := x.val.2
  have πc : Continuous π := continuous_snd.comp continuous_subtype_val
  have dc : Continuous (fun p : ActualFillingDouble d=>d (π p)) := A.dcont.comp πc
  have bc : IsClosed W.baseClosed := isClosed_iUnion_of_finite W.nativeClosed
  cases j with
  | original a =>
    exact (C.chart (.inl a)).open_source.inter (bc.isOpen_compl.preimage πc)
  | switch j a =>
    exact (C.chart (.inr j)).open_source.inter ((C.chart (.inl a)).open_source.inter
      (((W.sideOpen (W.label j)).preimage πc).inter
        ((isOpen_lt continuous_const dc).inter (isOpen_lt dc continuous_const))))
  | cap j =>
    exact (C.chart (.inr j)).open_source.inter (((W.sideOpen (W.label j)).preimage πc).inter
      (isOpen_lt dc continuous_const))

theorem physicalRoom_home (W : C30RTod5ActualSameTruncationShellRoster A L N)
    (j : C30RTod5ActualFillRoomIndex I T) :
    W.physicalRoom j⊆((A.closedWrittenDoubleCover.repackNative L).chart (physicalHome j)).source := by
  cases j <;> intro x X <;> exact X.1

theorem physicalRoom_old (W : C30RTod5ActualSameTruncationShellRoster A L N)
    (a₀ : Bool×I) (j : C30RTod5ActualFillRoomIndex I T) (R : (W.physicalKind j).hasRaw) :
    W.physicalRoom j⊆((A.closedWrittenDoubleCover.repackNative L).chart (.inl (oldHome a₀ j))).source := by
  cases j with
  | original a => exact fun _ X=>X.1
  | switch j a => exact fun _ X=>X.2.1
  | cap j => exact False.elim R

theorem physicalRoom_terminal (W : C30RTod5ActualSameTruncationShellRoster A L N)
    (j₀ : T) (j : C30RTod5ActualFillRoomIndex I T) (l : N) (R : (W.physicalKind j).modelLabel=some l) :
    physicalHome j=.inr (terminalHome j₀ j) ∧
    ∀ x∈W.physicalRoom j,x.val.2∈W.side l := by
  cases j with
  | original a => cases R
  | switch j a =>
    have h : W.label j=l := Option.some.inj R
    exact ⟨rfl,fun _ x=>h ▸ x.2.2.1⟩
  | cap j =>
    have h : W.label j=l := Option.some.inj R
    exact ⟨rfl,fun _ x=>h ▸ x.2.1⟩

theorem originalRoom_past_switch (W : C30RTod5ActualSameTruncationShellRoster A L N)
    (j : C30RTod5ActualFillRoomIndex I T) (h : W.physicalKind j=.original)
    (x : ActualFillingDouble d) (X : x∈W.physicalRoom j) (l : N) (Lh : x.val.2∈W.side l) :
    W.hi l≤d x.val.2 := by
  cases j with
  | original a =>
    exact (lt_of_not_ge (fun v=>X.2 (mem_iUnion.mpr ⟨l,Lh,v⟩))).le
  | switch j a => cases h
  | cap j => cases h

theorem capRoom_inside_plateau (W : C30RTod5ActualSameTruncationShellRoster A L N)
    (j : C30RTod5ActualFillRoomIndex I T) (l : N) (h : W.physicalKind j=.cap l)
    (x : ActualFillingDouble d) (X : x∈W.physicalRoom j) : d x.val.2≤W.lo l := by
  cases j with
  | original a => cases h
  | switch j a => cases h
  | cap j =>
    have h' : W.label j=l := ActualC30RNativeFillKind.cap.inj h
    exact h' ▸ X.2.2.le

/-- All genuine events of the very same physical double are covered
by original, overlapping switch, or joined cap rooms. This includes
the original cutoff level sets and the actual signed zero section.
Charts outside the truncation, or an arbitrary chart at the other
end, are never used to make up missing coverage. -/
theorem physicalRegions_cover_the_actual_double (W : C30RTod5ActualSameTruncationShellRoster A L N)
    (x : ActualFillingDouble d) :
    ∃ j,x∈W.physicalRoom j := by
  let C := A.closedWrittenDoubleCover.repackNative L
  have core (p : 0<d x.val.2) :
      ∃ a : Bool×I,x∈(C.chart (.inl a)).source := by
    obtain ⟨i,Ih⟩ := A.cover_pos x.val.2 p
    have absr := actualFillingDouble_abs_coordinate d A.dnonneg x
    have N : x.val.1≠0 := by
      intro h
      rw [h,abs_zero] at absr
      exact (ne_of_gt p) absr.symm
    by_cases G : 0<x.val.1
    · refine ⟨(true,i),?_⟩
      change x∈(A.closedWrittenDoubleCover.repackNativeChart L (.inl (true,i))).source
      rw [A.closedWrittenDoubleCover.repackNativeChart_source L (.inl (true,i))]
      exact ⟨Ih,G⟩
    · refine ⟨(false,i),?_⟩
      change x∈(A.closedWrittenDoubleCover.repackNativeChart L (.inl (false,i))).source
      rw [A.closedWrittenDoubleCover.repackNativeChart_source L (.inl (false,i))]
      exact ⟨Ih,lt_of_le_of_ne (le_of_not_gt G) N⟩
  by_cases X : x.val.2∈W.baseClosed
  · obtain ⟨l,lx,ld⟩ := mem_iUnion.mp X
    obtain ⟨j,lab,J⟩ := W.nativeRoom l x.val.2 lx (ld.trans_lt (W.hiLtOpen l))
    have jj : x∈(C.chart (.inr j)).source := by
      change x∈(A.closedWrittenDoubleCover.repackNativeChart L (.inr j)).source
      rw [A.closedWrittenDoubleCover.repackNativeChart_source L (.inr j)]
      exact J
    by_cases gap : d x.val.2<W.lo l
    · exact ⟨.cap j,jj,lab.symm ▸ lx,lab.symm ▸ gap⟩
    · have p : 0<d x.val.2 := (W.loPositive l).trans_le (not_lt.mp gap)
      obtain ⟨a,Ax⟩ := core p
      refine ⟨.switch j a,jj,Ax,?_⟩
      rw [lab]
      exact ⟨lx,(by linarith only [W.loPositive l,not_lt.mp gap]),ld.trans_lt (W.hiLtOpen l)⟩
  · have N : d x.val.2≠0 := by
      intro h
      obtain ⟨l,Lx⟩ := W.allJoins x.val.2 h
      exact X (mem_iUnion.mpr ⟨l,Lx,by rw [h]; exact (W.loPositive l).le.trans (W.loLtHi l).le⟩)
    obtain ⟨a,Ax⟩ := core (lt_of_le_of_ne (A.dnonneg _) N.symm)
    exact ⟨.original a,Ax,X⟩

end C30RTod5ActualSameTruncationShellRoster
end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.C30RTod5ActualSameTruncationShellRoster.physicalRegions_cover_the_actual_double
