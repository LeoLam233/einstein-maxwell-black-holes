import C30RSeatSpin.OriginalPhysicalEveryTrueAngularVertexHasItsOwnConnectedLinkAndExactRadialProductOnThePuncturedStarR3

/-! Form an actual point writer by finitely many supported moves in
the old angular charts. At zero the writer is exactly the initial
physical point. Each inactive move is literally the identity, and no
continuity of a coordinate writer beyond its own genuine target is
used. This is the local-addition construction for the original stable
angular bundle, not a newly chosen global angular chart. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Filter Metric Topology
open scoped Topology
noncomputable section
set_option autoImplicit false

variable {X Z E : Type*} [TopologicalSpace X] [TopologicalSpace Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

structure ActualNativeSupportedAngularMove (b : C(Z,X)) where
  room : OpenPartialHomeomorph X E
  support : Set Z
  supportClosed : IsClosed support
  velocity : C(Z,E)
  reads : ∀ z∈support,b z∈room.source
  off : ∀ z∉support,velocity z=0

namespace ActualNativeSupportedAngularMove
variable {b : C(Z,X)} (G : ActualNativeSupportedAngularMove (E:=E) b)
local notation "W" => (ℝ × Z × X)

def actualShiftSlot (p : W) : E := G.room p.2.2+p.1•G.velocity p.2.1

def actualShiftChartDomain : Set W :=
  {p | p.2.2∈G.room.source ∧ G.actualShiftSlot p∈G.room.target}

def actualShiftSupportComplement : Set W := {p | p.2.1∉G.support}

def actualNativeMoveDomain : Set W := G.actualShiftSupportComplement∪G.actualShiftChartDomain

def actualNativeMove (p : W) : X := by
  classical
  exact if p∈G.actualShiftChartDomain then G.room.symm (G.actualShiftSlot p) else p.2.2

theorem actual_angular_shift_is_continuous_in_its_own_original_source :
    ContinuousOn G.actualShiftSlot {p : W | p.2.2∈G.room.source} := by
  have h : ContinuousOn (fun p : W=>G.room p.2.2) {p : W | p.2.2∈G.room.source} :=
    G.room.continuousOn.comp continuous_snd.snd.continuousOn (fun _ hp=>hp)
  have r : Continuous (fun p : W=>p.1•G.velocity p.2.1) :=
    continuous_fst.smul (G.velocity.continuous.comp continuous_snd.fst)
  exact h.add r.continuousOn

theorem actual_angular_shift_domain_is_open : IsOpen G.actualShiftChartDomain := by
  let V : Set W := {p | p.2.2∈G.room.source}
  have vO : IsOpen V := G.room.open_source.preimage continuous_snd.snd
  exact G.actual_angular_shift_is_continuous_in_its_own_original_source.isOpen_inter_preimage vO G.room.open_target

theorem actual_native_angular_move_domain_is_open : IsOpen G.actualNativeMoveDomain :=
  (G.supportClosed.isOpen_compl.preimage continuous_snd.fst).union G.actual_angular_shift_domain_is_open

theorem actual_native_move_off_its_own_support_leaves_the_same_original_point_fixed
    (p : W) (off : p.2.1∉G.support) : G.actualNativeMove p=p.2.2 := by
  classical
  unfold actualNativeMove
  by_cases h : p∈G.actualShiftChartDomain
  · rw [if_pos h]
    change G.room.symm (G.room p.2.2+p.1•G.velocity p.2.1)=p.2.2
    rw [G.off p.2.1 off,smul_zero,add_zero,G.room.left_inv h.1]
  · rw [if_neg h]

theorem actual_native_move_has_its_own_true_value_in_its_actual_chart_domain
    (p : W) (h : p∈G.actualShiftChartDomain) :
    G.actualNativeMove p=G.room.symm (G.actualShiftSlot p) := by
  classical
  simp only [actualNativeMove,h,if_true]

theorem actual_native_move_of_an_actual_angular_point_is_continuous_on_its_own_open_domain :
    ContinuousOn G.actualNativeMove G.actualNativeMoveDomain := by
  have A : ContinuousOn G.actualNativeMove G.actualShiftSupportComplement := by
    apply continuous_snd.snd.continuousOn.congr
    exact fun p hp=>G.actual_native_move_off_its_own_support_leaves_the_same_original_point_fixed p hp
  have B : ContinuousOn G.actualNativeMove G.actualShiftChartDomain := by
    apply ContinuousOn.congr
      (G.room.symm.continuousOn.comp
        (G.actual_angular_shift_is_continuous_in_its_own_original_source.mono (fun _ h=>h.1))
        (fun p h=>h.2))
    exact fun p hp=>G.actual_native_move_has_its_own_true_value_in_its_actual_chart_domain p hp
  exact A.union_of_isOpen B (G.supportClosed.isOpen_compl.preimage continuous_snd.fst) G.actual_angular_shift_domain_is_open

theorem actual_native_move_at_zero_leaves_the_original_point_fixed (z : Z) (x : X) :
    G.actualNativeMove (0,z,x)=x := by
  classical
  by_cases h : x∈G.room.source
  · have inG : (0,z,x)∈G.actualShiftChartDomain := by
      refine ⟨h,?_⟩
      change G.room x+(0:ℝ)•G.velocity z∈G.room.target
      rw [zero_smul,add_zero]
      exact G.room.map_source h
    rw [G.actual_native_move_has_its_own_true_value_in_its_actual_chart_domain _ inG]
    change G.room.symm (G.room x+(0:ℝ)•G.velocity z)=x
    rw [zero_smul,add_zero,G.room.left_inv h]
  · exact if_neg (fun ht : (0,z,x)∈G.actualShiftChartDomain=>h ht.1)

theorem every_true_zero_section_point_is_in_the_same_native_move_domain (z : Z) :
    (0,z,b z)∈G.actualNativeMoveDomain := by
  by_cases h : z∈G.support
  · refine Or.inr ⟨G.reads z h,?_⟩
    change G.room (b z)+(0:ℝ)•G.velocity z∈G.room.target
    rw [zero_smul,add_zero]
    exact G.room.map_source (G.reads z h)
  · exact Or.inl h

def actualFiniteOriginalAngularPointWriter (S : List (ActualNativeSupportedAngularMove (E:=E) b)) (p : ℝ×Z) : X :=
  match S with
  | [] => b p.2
  | G::L => G.actualNativeMove (p.1,p.2,actualFiniteOriginalAngularPointWriter L p)

def actualFiniteOriginalAngularMoveDomain (S : List (ActualNativeSupportedAngularMove (E:=E) b)) : Set (ℝ×Z) :=
  match S with
  | [] => univ
  | G::L => actualFiniteOriginalAngularMoveDomain L ∩
      (fun p=>(p.1,p.2,actualFiniteOriginalAngularPointWriter L p)) ⁻¹' G.actualNativeMoveDomain

theorem the_same_finite_original_angular_moves_have_one_open_continuous_domain_around_the_entire_zero_section
    (S : List (ActualNativeSupportedAngularMove (E:=E) b)) :
    IsOpen (actualFiniteOriginalAngularMoveDomain S) ∧
    ContinuousOn (actualFiniteOriginalAngularPointWriter S) (actualFiniteOriginalAngularMoveDomain S) ∧
    (∀z,(0,z)∈actualFiniteOriginalAngularMoveDomain S) ∧
    ∀z,actualFiniteOriginalAngularPointWriter S (0,z)=b z := by
  induction S with
  | nil => exact ⟨isOpen_univ,(b.continuous.comp continuous_snd).continuousOn,fun _=>mem_univ _,
      fun _=>rfl⟩
  | cons head tail ih =>
    obtain ⟨Io,Ic,I0,base⟩ := ih
    let W₀ := actualFiniteOriginalAngularMoveDomain tail
    let F (p : ℝ×Z) := (p.1,p.2,actualFiniteOriginalAngularPointWriter tail p)
    have FF : ContinuousOn F W₀ := continuous_fst.continuousOn.prodMk
      (continuous_snd.continuousOn.prodMk Ic)
    let O := W₀∩F ⁻¹' head.actualNativeMoveDomain
    have Oo : IsOpen O := FF.isOpen_inter_preimage Io head.actual_native_angular_move_domain_is_open
    have c : ContinuousOn (head.actualNativeMove ∘ F) O :=
      head.actual_native_move_of_an_actual_angular_point_is_continuous_on_its_own_open_domain.comp
        (FF.mono inter_subset_left) (fun _ hp=>hp.2)
    refine ⟨Oo,c,?_ ,?_⟩
    · intro z
      refine ⟨I0 z,?_⟩
      change (0,z,actualFiniteOriginalAngularPointWriter tail (0,z))∈head.actualNativeMoveDomain
      rw [base]
      exact head.every_true_zero_section_point_is_in_the_same_native_move_domain z
    · intro z
      change head.actualNativeMove (0,z,actualFiniteOriginalAngularPointWriter tail (0,z))=b z
      rw [base,head.actual_native_move_at_zero_leaves_the_original_point_fixed]

end ActualNativeSupportedAngularMove
#print axioms ActualNativeSupportedAngularMove.the_same_finite_original_angular_moves_have_one_open_continuous_domain_around_the_entire_zero_section
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
