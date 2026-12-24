import C30RTod5TheActualInterpolatedDoubleKeepsItsOwnRawAndModelReflectionAcrossAllRoomsR3
import C30RTod5TheOriginalCarriedAndJoinedTemporalNormalsMakeOneSmoothPhysicalFutureColumnR3

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

namespace C30RTod5ActualSameTruncationShellRoster
variable {B E I T N : Type*} [TopologicalSpace B] [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype N]
  {d : B→ℝ} {A : ActualFillingOriginalInteriorAndTerminalCharts d I T E} {L : (ℝ×E)≃L[ℝ]SpaceModel}

/-- The second cutoff is not an independent choice of time cone.
It rises in the positive-width pre-switch buffer, while the true
metric cutoff is still zero. At and beyond the start of the
actual metric switch it is identically one. -/
def observerBufferRadius (W : C30RTod5ActualSameTruncationShellRoster A L N) (l : N) : ℝ :=
  (W.hi l+W.hiOpen l)/2

def observerJoinCoefficient (W : C30RTod5ActualSameTruncationShellRoster A L N) :
    ActualFillingDouble d→ℝ :=
  c30rTod5ActualFiniteLabelRadialCutoff W.side W.hi W.observerBufferRadius

def actualTemporalEndZone (W : C30RTod5ActualSameTruncationShellRoster A L N) : Set (ActualFillingDouble d) :=
  ⋃ l,{x|x.val.2∈W.side l ∧ d x.val.2<W.hiOpen l}

theorem observerJoinCoefficient_on_actual_end (W : C30RTod5ActualSameTruncationShellRoster A L N)
    (x : ActualFillingDouble d) (l : N) (X : x.val.2∈W.side l) :
    W.observerJoinCoefficient x=
      c30rTod5ActualRadialFillCutoff (W.hi l) (W.observerBufferRadius l) (d x.val.2) :=
  c30rTod5_actual_end_cutoff_reads_the_same_radius_of_its_unique_physical_label
    W.side W.hi W.observerBufferRadius W.sideDisjoint x l X

/-- The nontrivial mix of the two true normals only occurs in the
part where the original metric is still unchanged and the actual
stationary time is already temporal. Beyond this overlap the
original carried direction is not used in the altered cap. -/
theorem observerJoinCoefficient_carries_the_true_two_open_regions
    (W : C30RTod5ActualSameTruncationShellRoster A L N) (x : ActualFillingDouble d) :
    W.observerJoinCoefficient x∈Icc (0:ℝ) 1 ∧
      (W.observerJoinCoefficient x<1→x.val.2∉W.baseClosed) ∧
      (0<W.observerJoinCoefficient x→x∈W.actualTemporalEndZone) := by
  have h (l : N) : W.hi l<W.observerBufferRadius l := by
    dsimp only [observerBufferRadius]; linarith only [W.hiLtOpen l]
  have h' (l : N) : W.observerBufferRadius l<W.hiOpen l := by
    dsimp only [observerBufferRadius]; linarith only [W.hiLtOpen l]
  have zero (L : ∀ l,x.val.2∈W.side l→W.observerBufferRadius l≤d x.val.2) :
      W.observerJoinCoefficient x=0 :=
    (c30rTod5_actual_end_cutoff_has_one_value_on_both_copies_and_is_zero_off_its_actual_support
      W.side W.hi W.observerBufferRadius x).2 L h
  refine ⟨?_,?_,?_⟩
  · by_cases Y : ∃ l,x.val.2∈W.side l
    · obtain ⟨l,L⟩ := Y
      rw [W.observerJoinCoefficient_on_actual_end x l L]
      exact (c30rTod5_actual_radial_fill_cutoff_lives_in_the_same_physical_units _ _ (h l)).2.1 _
    · rw [zero (fun l Ll=>False.elim (Y ⟨l,Ll⟩))]
      exact ⟨le_rfl,zero_le_one⟩
  · intro A Z
    obtain ⟨l,L,D⟩ := mem_iUnion.mp Z
    rw [W.observerJoinCoefficient_on_actual_end x l L,
      (c30rTod5_actual_radial_fill_cutoff_lives_in_the_same_physical_units _ _ (h l)).2.2.1 _ D] at A
    exact (lt_irrefl (1:ℝ)) A
  · intro A
    by_contra Z
    have r (l : N) (L : x.val.2∈W.side l) : W.observerBufferRadius l≤d x.val.2 := by
      have n : ¬d x.val.2<W.hiOpen l := fun n=>Z (mem_iUnion.mpr ⟨l,L,n⟩)
      exact (h' l).le.trans (not_lt.mp n)
    rw [zero r] at A
    exact (lt_irrefl (0:ℝ)) A

theorem observerJoinCoefficient_is_continuous_on_the_same_actual_double
    (W : C30RTod5ActualSameTruncationShellRoster A L N)
    (closedBuffer : ∀ l,IsClosed {p : B | p∈W.side l ∧ d p≤W.observerBufferRadius l}) :
    Continuous W.observerJoinCoefficient := by
  classical
  let π (x : ActualFillingDouble d) := x.val.2
  have πc : Continuous π := continuous_snd.comp continuous_subtype_val
  have dC : Continuous (d∘π) := A.dcont.comp πc
  let S (l : N) (x : ActualFillingDouble d) :=
    if π x∈W.side l then c30rTod5ActualRadialFillCutoff (W.hi l) (W.observerBufferRadius l) (d (π x)) else 0
  change Continuous (fun x=>∑ l : N,S l x)
  apply continuous_finset_sum
  intro l _
  have h : W.hi l<W.observerBufferRadius l := by
    dsimp only [observerBufferRadius]; linarith only [W.hiLtOpen l]
  obtain ⟨p,_,_,off⟩ := c30rTod5_actual_radial_fill_cutoff_lives_in_the_same_physical_units _ _ h
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases X : π x∈W.side l
  · apply (p.continuous.comp dC).continuousAt.congr
    filter_upwards [((W.sideOpen l).preimage πc).mem_nhds X] with y Y
    exact (if_pos Y).symm
  · let Z := {p : B | p∈W.side l ∧ d p≤W.observerBufferRadius l}
    have X' : x∈π ⁻¹' Zᶜ := fun f=>X f.1
    apply continuousAt_const.congr
    filter_upwards [((closedBuffer l).isOpen_compl.preimage πc).mem_nhds X'] with y Y
    by_cases L : π y∈W.side l
    · have R : W.observerBufferRadius l≤d (π y) := le_of_not_ge (fun g=>Y ⟨L,g⟩)
      exact ((if_pos L).trans (off _ R)).symm
    · exact (if_neg L).symm

theorem observerJoinCoefficient_vanishes_as_a_germ_outside_the_actual_temporal_zone
    (W : C30RTod5ActualSameTruncationShellRoster A L N)
    (closedBuffer : ∀ l,IsClosed {p : B | p∈W.side l ∧ d p≤W.observerBufferRadius l})
    (x : ActualFillingDouble d) (X : x∉W.actualTemporalEndZone) :
    ∀ᶠ y in 𝓝 x,W.observerJoinCoefficient y=0 := by
  let π (x : ActualFillingDouble d) := x.val.2
  have πc : Continuous π := continuous_snd.comp continuous_subtype_val
  let K := ⋃ l,{p : B | p∈W.side l ∧ d p≤W.observerBufferRadius l}
  have Kc : IsClosed K := isClosed_iUnion_of_finite closedBuffer
  have X' : x∈π ⁻¹' Kᶜ := by
    intro Z
    obtain ⟨l,L,R⟩ := mem_iUnion.mp Z
    have h : W.observerBufferRadius l<W.hiOpen l := by
      dsimp only [observerBufferRadius]; linarith only [W.hiLtOpen l]
    exact X (mem_iUnion.mpr ⟨l,L,R.trans_lt h⟩)
  filter_upwards [(Kc.isOpen_compl.preimage πc).mem_nhds X'] with y Y
  refine (c30rTod5_actual_end_cutoff_has_one_value_on_both_copies_and_is_zero_off_its_actual_support
    W.side W.hi W.observerBufferRadius y).2 ?_ ?_
  · intro l L
    exact le_of_not_ge (fun f=>Y (mem_iUnion.mpr ⟨l,L,f⟩))
  · intro l
    dsimp only [observerBufferRadius]
    linarith only [W.hiLtOpen l]

theorem physicalRoom_on_the_full_actual_temporal_end_zone
    (W : C30RTod5ActualSameTruncationShellRoster A L N) (x : ActualFillingDouble d)
    (X : x∈W.actualTemporalEndZone) :
    ∃ (j : C30RTod5ActualFillRoomIndex I T) (l : N),x∈W.physicalRoom j ∧ (W.physicalKind j).modelLabel=some l := by
  let C := A.closedWrittenDoubleCover.repackNative L
  obtain ⟨l,Lx,high⟩ := mem_iUnion.mp X
  obtain ⟨t,lt,tS⟩ := W.nativeRoom l x.val.2 Lx high
  have T : x∈(C.chart (.inr t)).source := by
    change x∈(A.closedWrittenDoubleCover.repackNativeChart L (.inr t)).source
    rw [A.closedWrittenDoubleCover.repackNativeChart_source L (.inr t)]
    exact tS
  by_cases r : d x.val.2<W.lo l
  · exact ⟨.cap t,W.label t,⟨T,lt.symm ▸ Lx,lt.symm ▸ r⟩,rfl⟩
  · have low : W.lo l≤d x.val.2 := not_lt.mp r
    have pos := (W.loPositive l).trans_le low
    obtain ⟨i,iS⟩ := A.cover_pos x.val.2 pos
    have az := actualFillingDouble_abs_coordinate d A.dnonneg x
    have xNZ : x.val.1≠0 := by
      intro h
      rw [h,abs_zero] at az
      exact pos.ne' az.symm
    have one : ∃ b : Bool,x∈(C.chart (.inl (b,i))).source := by
      by_cases s : 0<x.val.1
      · refine ⟨true,?_⟩
        change x∈(A.closedWrittenDoubleCover.repackNativeChart L (.inl (true,i))).source
        rw [A.closedWrittenDoubleCover.repackNativeChart_source L (.inl (true,i))]
        exact ⟨iS,s⟩
      · refine ⟨false,?_⟩
        change x∈(A.closedWrittenDoubleCover.repackNativeChart L (.inl (false,i))).source
        rw [A.closedWrittenDoubleCover.repackNativeChart_source L (.inl (false,i))]
        exact ⟨iS,lt_of_le_of_ne (le_of_not_gt s) xNZ⟩
    obtain ⟨b,B⟩ := one
    refine ⟨.switch t (b,i),W.label t,⟨T,B,?_⟩,rfl⟩
    rw [lt]
    exact ⟨Lx,by linarith only [low,W.loPositive l],high⟩

end C30RTod5ActualSameTruncationShellRoster
end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.C30RTod5ActualSameTruncationShellRoster.observerJoinCoefficient_carries_the_true_two_open_regions
#print axioms EMClassification.Tod4.C30RTod5ActualSameTruncationShellRoster.observerJoinCoefficient_is_continuous_on_the_same_actual_double
#print axioms EMClassification.Tod4.C30RTod5ActualSameTruncationShellRoster.physicalRoom_on_the_full_actual_temporal_end_zone
