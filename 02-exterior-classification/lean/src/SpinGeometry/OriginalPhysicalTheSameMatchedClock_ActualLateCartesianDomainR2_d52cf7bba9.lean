import C30RTod5TheCofinalPhysicalEndReplacementKeepsTheSameOriginalOrbitCoreAndNativeClockWindows
import integration_tod3.RestActualOriginalPhysicalEndReceipt

/-! Restrict the matched harmonic annulus only after its time-zero
identity has been proved. The new log book still has the old inner
rooms, fields, and clocks. Each new closed outer layer is the same
old closed layer; the cutoff is strictly inside the new room. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Topology TopologicalSpace Tod4 RestHarmonic
open scoped Topology
noncomputable section
set_option autoImplicit false

variable {Q I : Type*} [TopologicalSpace Q] [Finite I]

theorem the_same_matched_log_clock_book_keeps_all_inner_rooms_and_deep_cuts_when_only_its_outer_room_is_restricted_to_a_later_cartesian_radius
    (C : ActualGraphNativeLogClockCollars Q (Option I))
    (k : OpenPartialHomeomorph Q SpaceModel) (e : OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))
    (b r : ℝ) (bp : 0<b) (br : b<r)
    (et : e.target=Ioi (Real.log b) ×ˢ (univ : Set ActualEndUnitSphere))
    (es : e.source={q|q∈k.source ∧ b<‖k q‖})
    (room : (C.room none : Set Q)=e.source) (depth : C.depth none=fun q=>(e q).1)
    (rad : ∀q∈e.source,(e q).1=Real.log ‖k q‖) :
    ∃ (C' : ActualGraphNativeLogClockCollars Q (Option I))
      (e' : OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere)),
      (C'.room none : Set Q)=e'.source ∧ C'.depth=C.depth ∧
      (∀i : I,C'.room (some i)=C.room (some i) ∧ C'.start (some i)=C.start (some i)) ∧
      C.start none≤C'.start none ∧
      e'.target=Ioi (Real.log r) ×ˢ (univ : Set ActualEndUnitSphere) ∧
      e'.source={q|q∈k.source ∧ r<‖k q‖} ∧
      (e' : Q→ℝ×ActualEndUnitSphere)=(e : Q→ℝ×ActualEndUnitSphere) ∧
      (e'.symm : ℝ×ActualEndUnitSphere→Q)=(e.symm : ℝ×ActualEndUnitSphere→Q) ∧
      ∀j d,C'.start j≤d→C'.above j d=C.above j d := by
  classical
  let s := Real.log r
  have rp : 0<r := bp.trans br
  have bs : Real.log b<s := Real.log_lt_log bp br
  let V : Set (ℝ×ActualEndUnitSphere) := Ioi s ×ˢ univ
  have Vo : IsOpen V := isOpen_Ioi.prod isOpen_univ
  let e' := (e.symm.restrOpen V Vo).symm
  have tar : e'.target=V := by
    ext z
    change (z∈e.target ∧ z∈V) ↔ z∈V
    rw [et]
    exact ⟨And.right,fun h=>⟨⟨bs.trans h.1,h.2⟩,h⟩⟩
  have sr : e'.source=(C.above none s:Set Q) := by
    ext q
    change (q∈e.source ∧ e q∈V) ↔ (q∈(C.room none:Set Q) ∧ s<C.depth none q)
    rw [room,depth]
    simp only [V,mem_prod,mem_Ioi,mem_univ,and_true]
  have es' : e'.source={q|q∈k.source ∧ r<‖k q‖} := by
    rw [sr]
    ext q
    change (q∈(C.room none:Set Q) ∧ s<C.depth none q) ↔ (q∈k.source ∧ r<‖k q‖)
    rw [room,depth]
    constructor
    · rintro ⟨h,u⟩
      change s<(e q).1 at u
      rw [rad q h] at u
      have hq : q∈k.source ∧ b<‖k q‖ := by
        rw [es] at h
        exact h
      exact ⟨hq.1,(Real.log_lt_log_iff rp (bp.trans hq.2)).mp u⟩
    · rintro ⟨h,u⟩
      have hq : q∈e.source := by
        rw [es]
        exact ⟨h,br.trans u⟩
      refine ⟨hq,?_⟩
      change s<(e q).1
      rw [rad q hq]
      exact Real.log_lt_log rp u
  let U : Option I→Opens Q := fun | none=>C.above none s | some i=>C.room (some i)
  let t : Option I→ℝ := fun | none=>max (C.start none) (s+1) | some i=>C.start (some i)
  have incl (j : Option I) : (U j:Set Q)⊆(C.room j:Set Q) := by
    cases j with
    | none => exact fun _ h=>h.1
    | some i=>exact Subset.rfl
  have start (j : Option I) : C.start j≤t j := by
    cases j with
    | none => exact le_max_left _ _
    | some i=>exact le_rfl
  have cutoff : s<t none := (lt_add_of_pos_right s zero_lt_one).trans_le (le_max_right _ _)
  have above (j : Option I) (d : ℝ) (hd : t j≤d) :
      (U j:Set Q)∩(C.depth j) ⁻¹' Ioi d = (C.above j d:Set Q) := by
    cases j with
    | none =>
      ext q
      change ((q∈(C.room none:Set Q) ∧ s<C.depth none q) ∧ d<C.depth none q) ↔
        (q∈(C.room none:Set Q) ∧ d<C.depth none q)
      exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,((cutoff.trans_le hd).trans h.2)⟩,h.2⟩⟩
    | some i=>rfl
  let C' : ActualGraphNativeLogClockCollars Q (Option I) := {
    room:=U,depth:=C.depth,start:=t
    continuousDepth:=fun j=>(C.continuousDepth j).mono (incl j)
    separate:=fun i j ne=>(C.separate i j ne).mono (incl i) (incl j)
    closedHigh:=by
      intro j p hp
      cases j with
      | none =>
        have eq : (U none:Set Q)∩(C.depth none) ⁻¹' Ici p =
            (C.room none:Set Q)∩(C.depth none) ⁻¹' Ici p := by
          ext q
          change ((q∈(C.room none:Set Q) ∧ s<C.depth none q) ∧ p≤C.depth none q) ↔
            (q∈(C.room none:Set Q) ∧ p≤C.depth none q)
          exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,(cutoff.trans_le (hp.trans h.2))⟩,h.2⟩⟩
        rw [eq]
        exact C.closedHigh none p ((start none).trans hp)
      | some i => exact C.closedHigh (some i) p hp
    compactSlab:=by
      intro j p hp
      cases j with
      | none =>
        have eq : (U none:Set Q)∩(C.depth none) ⁻¹' Icc (t none) p =
            ((C.room none:Set Q)∩(C.depth none) ⁻¹' Icc (C.start none) p) ∩
              ((C.room none:Set Q)∩(C.depth none) ⁻¹' Ici (t none)) := by
          ext q
          change ((q∈(C.room none:Set Q) ∧ s<C.depth none q) ∧ t none≤C.depth none q ∧ C.depth none q≤p) ↔
            (q∈(C.room none:Set Q) ∧ C.start none≤C.depth none q ∧ C.depth none q≤p) ∧
            (q∈(C.room none:Set Q) ∧ t none≤C.depth none q)
          exact ⟨fun h=>⟨⟨h.1.1,(start none).trans h.2.1,h.2.2⟩,⟨h.1.1,h.2.1⟩⟩,
            fun h=>⟨⟨h.1.1,cutoff.trans_le h.2.2⟩,h.2.2,h.1.2.2⟩⟩
        rw [eq]
        exact (C.compactSlab none p ((start none).trans hp)).inter_right
          (C.closedHigh none (t none) (start none))
      | some i => exact C.compactSlab (some i) p hp
    initialComplement:=by
      change IsCompact (⋃ j, (U j:Set Q)∩(C.depth j) ⁻¹' Ioi (t j))ᶜ
      rw [funext (fun j=>above j (t j) le_rfl)]
      exact c30rTod5_the_old_native_log_clock_book_has_compact_complement_at_every_later_individual_depth C t start }
  refine ⟨C',e',sr.symm,rfl,fun _=>⟨rfl,rfl⟩,start none,tar,es',rfl,rfl,?_⟩
  intro j d hd
  exact SetLike.ext' (above j d hd)

#print axioms the_same_matched_log_clock_book_keeps_all_inner_rooms_and_deep_cuts_when_only_its_outer_room_is_restricted_to_a_later_cartesian_radius
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
