import C30RSeatSpin.OriginalPhysicalTheActualHeightDoubleRetainsEveryUnboundedOriginalEndOnBothGraphsAndItsVerySameCompactRemainderR3

/-! Unchanged end labels when the actual finite faces are added to the
original open section. The genuinely noncompact ends are transferred
from its own quotient to the filled half, not reconstructed there.
The missing finite tails lie in their real compact physical caps and
are not counted as unbounded ends of the Dirac double. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology Tod4 SpinEnd
open scoped Topology
noncomputable section
set_option autoImplicit false

universe u v p w a
variable {X : Type u} {Q : Type v} [TopologicalSpace X] [TopologicalSpace Q]
  {b : X→ℝ}
local notation "S" => (b ⁻¹' Set.Ioi (0:ℝ))

def actualSpinOldOrbitCollarOnTheSameFilledOpenHalf
    (bc : Continuous b) (e : S≃ₜ Q) {Z : Type a} [TopologicalSpace Z]
    (C : ActualTopologicalProductCollar Q Z)
    (ε : ℝ) (εp : 0<ε) (away : ∀x∈(C.U:Set Q),ε≤b (e.symm x).val) :
    ActualTopologicalProductCollar X Z := by
  let U : Set S := e ⁻¹' (C.U:Set Q)
  have Uo : IsOpen U := C.U.isOpen.preimage e.continuous
  have So : IsOpen S := isOpen_lt continuous_const bc
  let W : TopologicalSpace.Opens X := ⟨Subtype.val '' U,So.isOpenMap_subtype_val U Uo⟩
  have wread (x : X) (h : x∈W) : ∃ hp : 0<b x,e ⟨x,hp⟩∈C.U := by
    obtain ⟨⟨_,hp⟩,obj,rfl⟩:=h
    exact ⟨hp,obj⟩
  let r : W→S := fun x=>⟨x.val,(wread x.val x.property).choose⟩
  let hcod : W≃ₜ C.U := {
    toFun := fun x=>⟨e (r x),(wread x.val x.property).choose_spec⟩
    invFun := fun x=>⟨(e.symm x.val).val,⟨e.symm x.val,by
      change e (e.symm x.val)∈(C.U:Set Q)
      rw [e.apply_symm_apply]
      exact x.property,rfl⟩⟩
    left_inv := by
      intro x
      apply Subtype.ext
      change (e.symm (e (r x))).val=x.val
      exact congrArg (fun y : S=>y.val) (e.symm_apply_apply (r x))
    right_inv := fun x=>Subtype.ext (e.apply_symm_apply x.val)
    continuous_toFun := (e.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
    continuous_invFun := ((continuous_subtype_val.comp e.symm.continuous).comp continuous_subtype_val).subtype_mk _ }
  refine {U:=W,lower:=C.lower,coordinates:=hcod.trans C.coordinates,closedTail:=?_}
  intro z zh
  let K : Set Q := {x|∃hx:x∈(C.U:Set Q),z≤(C.coordinates ⟨x,hx⟩).2.val}
  have Lc : IsClosed (e ⁻¹' K) := (C.closedTail z zh).preimage e.continuous
  obtain ⟨F,Fc,Fr⟩ := isClosed_induced_iff.mp Lc
  change IsClosed {x:X|∃hx:x∈W,z≤(C.coordinates ⟨e (r ⟨x,hx⟩),(wread x hx).choose_spec⟩).2.val}
  have eq : {x:X|∃hx:x∈W,z≤(C.coordinates ⟨e (r ⟨x,hx⟩),(wread x hx).choose_spec⟩).2.val} =
      F ∩ {x:X|ε≤b x} := by
    ext x
    constructor
    · rintro ⟨hx,h⟩
      have H : r ⟨x,hx⟩∈e ⁻¹' K := ⟨(wread x hx).choose_spec,h⟩
      have inF : x∈F := by
        change r ⟨x,hx⟩∈Subtype.val ⁻¹' F
        rwa [Fr]
      have awayx := away (e (r ⟨x,hx⟩)) (wread x hx).choose_spec
      rw [e.symm_apply_apply] at awayx
      exact ⟨inF,awayx⟩
    · rintro ⟨hF,hb⟩
      let y : S := ⟨x,εp.trans_le hb⟩
      have eK : y∈e ⁻¹' K := by rw [←Fr];exact hF
      obtain ⟨hC,hdepth⟩ := eK
      let hx : x∈W := ⟨y,hC,rfl⟩
      exact ⟨hx,hdepth⟩
  rw [eq]
  exact Fc.inter (isClosed_le continuous_const bc)

theorem actual_spin_the_filled_half_keeps_the_actual_quotient_chart_both_depth_and_angle
    (bc : Continuous b) (e : S≃ₜ Q) {Z : Type a} [TopologicalSpace Z]
    (C : ActualTopologicalProductCollar Q Z)
    (ε : ℝ) (εp : 0<ε) (away : ∀x∈(C.U:Set Q),ε≤b (e.symm x).val) :
    let A:=actualSpinOldOrbitCollarOnTheSameFilledOpenHalf bc e C ε εp away
    (∀x,(x∈A.U)↔∃ hx:0<b x,e ⟨x,hx⟩∈C.U) ∧
      ∀ (x : X) (hx : x∈A.U) (hp : 0<b x) (hC : e ⟨x,hp⟩∈C.U),
        A.coordinates ⟨x,hx⟩=C.coordinates ⟨e ⟨x,hp⟩,hC⟩ := by
  intro A
  refine ⟨?_,fun _ _ _ _=>rfl⟩
  intro x
  constructor
  · rintro ⟨⟨_,hp⟩,hC,rfl⟩
    exact ⟨hp,hC⟩
  · rintro ⟨hp,hC⟩
    exact ⟨⟨x,hp⟩,hC,rfl⟩

variable {I : Type p} {J : Type w} [Fintype I] [Fintype J]
  {Y : I⊕J→Type a} [∀ l,TopologicalSpace (Y l)]

/-- The labels in the left summand genuinely go to infinity. Those
in the right summand are the compact faces of this same section;
their attached caps use the identical native logarithmic radius,
read back as a true positive physical radius exp(-s). -/
theorem actual_spin_the_original_cut_with_its_own_finite_physical_caps_gives_the_same_filled_half_and_its_true_compact_remaining_cut
    [∀ j : J,CompactSpace (Y (.inr j))]
    (bc : Continuous b) (bn : ∀x,0≤b x) (e : S≃ₜ Q)
    (C : ∀i,ActualTopologicalProductCollar Q (Y i)) (d : I⊕J→ℝ)
    (sep : Pairwise (fun i j=>Disjoint ((C i).U:Set Q) ((C j).U:Set Q)))
    (original : IsCompact (originalDistinctAngularEndCut C d (Finset.univ : Finset (I⊕J))))
    (ε : I→ℝ) (εp : ∀ i,0<ε i)
    (away : ∀i : I,∀x∈((C (.inl i)).U:Set Q),ε i≤b (e.symm x).val)
    (cap : ∀ j : J,C(Y (.inr j)×Icc (0:ℝ) (Real.exp (-d (.inr j))),X))
    (seam : ∀x,b x=0→∃ j : J,∃ y : Y (.inr j),
      cap j (y,⟨0,le_rfl,(Real.exp_pos _).le⟩)=x)
    (capRead : ∀ (j : J) (q : Q) (hq : q∈(C (.inr j)).U),
      let y := (C (.inr j)).coordinates ⟨q,hq⟩
      ∀ h : d (.inr j)<y.2.val,
        cap j (y.1,⟨Real.exp (-y.2.val),(Real.exp_pos _).le,
          Real.exp_le_exp.mpr (neg_le_neg h.le)⟩)=(e.symm q).val) :
    let A := fun i : I=>actualSpinOldOrbitCollarOnTheSameFilledOpenHalf bc e (C (.inl i)) (ε i) (εp i) (away i)
    (∀i,∀x∈((A i).U:Set X),0<b x) ∧
    Pairwise (fun i j=>Disjoint ((A i).U:Set X) ((A j).U:Set X)) ∧
    IsCompact (originalDistinctAngularEndCut A (fun i=>d (.inl i)) (Finset.univ : Finset I)) := by
  classical
  intro A
  have memA (i : I) (x : X) :
      x∈(A i).U↔∃ hp:0<b x,e ⟨x,hp⟩∈(C (.inl i)).U :=
    (actual_spin_the_filled_half_keeps_the_actual_quotient_chart_both_depth_and_angle
      bc e (C (.inl i)) (ε i) (εp i) (away i)).1 x
  refine ⟨fun i x hx=>((memA i x).mp hx).choose,?_,?_⟩
  · intro i j ne
    apply Set.disjoint_left.mpr
    intro x h_i h_j
    obtain ⟨hp,q_i⟩ := (memA i x).mp h_i
    obtain ⟨_,q_j⟩ := (memA j x).mp h_j
    exact Set.disjoint_left.mp (sep (show Sum.inl i≠(Sum.inl j : I⊕J) from fun z=>ne (Sum.inl.inj z))) q_i q_j
  let Kq := originalDistinctAngularEndCut C d (Finset.univ : Finset (I⊕J))
  let Kx := originalDistinctAngularEndCut A (fun i=>d (.inl i)) (Finset.univ : Finset I)
  let F := ⋃ j : J,range (cap j)
  let jx := fun q : Q=>(e.symm q).val
  have Fc : IsCompact F := isCompact_iUnion (fun j=>by
    let _ : CompactSpace (Icc (0:ℝ) (Real.exp (-d (.inr j)))) :=
      isCompact_iff_compactSpace.mp isCompact_Icc
    exact isCompact_range (cap j).continuous)
  have Qc : IsCompact (jx '' Kq) := original.image (continuous_subtype_val.comp e.symm.continuous)
  have KxEq : Kx = (⋃i : I,(actualSpinTrueOpenTailAbovePhysicalHeight (A i) (d (.inl i)) : Set X))ᶜ := by
    ext x
    constructor
    · intro hx hn
      obtain ⟨i,hi⟩:=mem_iUnion.mp hn
      obtain ⟨dom,deep⟩:=(actual_spin_membership_in_the_true_deep_collar_uses_the_actual_radial_coordinate
        (A i) (d (.inl i)) x).mp hi
      exact (not_le_of_gt deep) (hx i (Finset.mem_univ _) dom)
    · intro hn i _ dom
      exact le_of_not_gt (fun deeper=>hn (mem_iUnion.mpr ⟨i,
        (actual_spin_membership_in_the_true_deep_collar_uses_the_actual_radial_coordinate
          (A i) (d (.inl i)) x).mpr ⟨dom,deeper⟩⟩))
  have Kxc : IsClosed Kx := by
    rw [KxEq]
    exact (isOpen_iUnion (fun i=>(actualSpinTrueOpenTailAbovePhysicalHeight (A i) (d (.inl i))).isOpen)).isClosed_compl
  apply (Fc.union Qc).of_isClosed_subset Kxc
  intro x hx
  by_cases hp : 0<b x
  · let u : S := ⟨x,hp⟩
    let q : Q := e u
    have qx : jx q=x := congrArg Subtype.val (e.symm_apply_apply u)
    by_cases hq : q∈Kq
    · exact Or.inr ⟨q,hq,qx⟩
    have hit : ∃ l,∃ hl : q∈((C l).U:Set Q),d l<((C l).coordinates ⟨q,hl⟩).2.val := by
      by_contra no
      push_neg at no
      exact hq (fun i _ h=>no i h)
    obtain ⟨l,hl,deep⟩ := hit
    cases l with
    | inl i =>
      have hxA := (memA i x).mpr ⟨hp,hl⟩
      have hcoord := (actual_spin_the_filled_half_keeps_the_actual_quotient_chart_both_depth_and_angle
        bc e (C (.inl i)) (ε i) (εp i) (away i)).2 x hxA hp hl
      have shallow : ((A i).coordinates ⟨x,hxA⟩).2.val≤d (.inl i) := hx i (Finset.mem_univ _) hxA
      rw [hcoord] at shallow
      exact ((not_le_of_gt deep) shallow).elim
    | inr j =>
      refine Or.inl (mem_iUnion.mpr ⟨j,?_⟩)
      let y := (C (.inr j)).coordinates ⟨q,hl⟩
      exact ⟨(y.1,⟨Real.exp (-y.2.val),(Real.exp_pos _).le,Real.exp_le_exp.mpr (neg_le_neg deep.le)⟩),
        (capRead j q hl deep).trans qx⟩
  · obtain ⟨j,y,h⟩:=seam x (le_antisymm (le_of_not_gt hp) (bn x))
    exact Or.inl (mem_iUnion.mpr ⟨j,⟨(y,⟨0,le_rfl,(Real.exp_pos _).le⟩),h⟩⟩)

#print axioms actualSpinOldOrbitCollarOnTheSameFilledOpenHalf
#print axioms actual_spin_the_filled_half_keeps_the_actual_quotient_chart_both_depth_and_angle
#print axioms actual_spin_the_original_cut_with_its_own_finite_physical_caps_gives_the_same_filled_half_and_its_true_compact_remaining_cut
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
