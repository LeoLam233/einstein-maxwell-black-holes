import integration_tod3.SpinActualPhysicalDualStarDoubleCoverFromFiniteIncidentTetrahedra

/-! The non-vertex stars of a triangulated original compact core have
a line of tetrahedra (boundary) or a circular line of tetrahedra
(interior). A mod-two 2-cycle supplies exactly the wrap equation
around an interior primal edge. Construct complementary side labels
on the physical tetrahedra without assuming their existence.
Vertex-link regularity remains a separate geometric case. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Function
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem actual_spin_two_chain_constructs_linear_fan_labels {n:ℕ} (z:Fin n→ZMod 2) :
    ∃q:Fin (n+1)→ZMod 2,q 0=0 ∧ q (Fin.last n)=∑i:Fin n,z i ∧
      ∀i:Fin n,q i.castSucc+q i.succ=z i := by
  induction n with
  | zero =>
    refine ⟨fun _=>0,rfl,?_,fun i=>Fin.elim0 i⟩
    simp
  | succ n ih =>
    obtain ⟨q,q0,qL,adj⟩:=ih (fun i:Fin n=>z i.succ)
    let f:Fin (n+2)→ZMod 2:=Fin.cases 0 (fun j=>z 0+q j)
    refine ⟨f,rfl,?_,?_⟩
    · change z 0+q (Fin.last n)=∑i:Fin (n+1),z i
      rw [qL,Fin.sum_univ_succ]
    · intro i
      refine Fin.cases ?_ (fun j=>?_) i
      · change 0+(z 0+q 0)=z 0
        rw [q0,add_zero,zero_add]
      · change z 0+q j.castSucc+(z 0+q j.succ)=z j.succ
        rw [show z 0+q j.castSucc+(z 0+q j.succ)=(z 0+z 0)+(q j.castSucc+q j.succ) from by abel,
          ActualDualWalk.zmod_two_add_self,zero_add,adj]

theorem actual_spin_local_fan_labels_on_physical_tets
    {Tet F:Type*} (lo hi:F→Tet) (z:F→ZMod 2) (n:ℕ) (t:Fin (n+1)→Tet) (ti:Injective t)
    (e:Fin n→F) (ζ:Option F) (faces:Set F)
    (line:∀f∈faces,(∃i:Fin n,e i=f ∧
      ((lo f=t i.castSucc ∧ hi f=t i.succ) ∨ (hi f=t i.castSucc ∧ lo f=t i.succ))) ∨
      (ζ=some f ∧ ((lo f=t (Fin.last n) ∧ hi f=t 0) ∨ (hi f=t (Fin.last n) ∧ lo f=t 0))))
    (wrap:∀f,ζ=some f→(∑i:Fin n,z (e i))+z f=0) :
    ∃q:Tet→ZMod 2,q (t 0)=0 ∧ ∀f∈faces,q (lo f)+q (hi f)=z f := by
  classical
  obtain ⟨p,p0,pL,link⟩:=actual_spin_two_chain_constructs_linear_fan_labels (fun i=>z (e i))
  let q:=fun x:Tet=>if h:x∈range t then p (Classical.choose h) else 0
  have rd (i:Fin (n+1)) : q (t i)=p i := by
    have h:t i∈range t:=⟨i,rfl⟩
    change (if h':t i∈range t then p (Classical.choose h') else 0)=p i
    rw [dite_eq_left h,ti (Classical.choose_spec h)]
  refine ⟨q,(rd _).trans p0,?_⟩
  intro f hf
  rcases line f hf with ⟨i,ei,a|a⟩|⟨zf,a|a⟩
  · rw [a.1,a.2,rd,rd,←ei];exact link i
  · rw [a.1,a.2,rd,rd,add_comm,←ei];exact link i
  · rw [a.1,a.2,rd,rd,p0,add_zero,pL]
    have x:=congrArg (fun w:ZMod 2=>w+z f) (wrap f zf)
    simpa only [add_assoc,ActualDualWalk.zmod_two_add_self,add_zero,zero_add] using x
  · rw [a.1,a.2,rd,rd,p0,zero_add,pL]
    have x:=congrArg (fun w:ZMod 2=>w+z f) (wrap f zf)
    simpa only [add_assoc,ActualDualWalk.zmod_two_add_self,add_zero,zero_add] using x

#print axioms actual_spin_two_chain_constructs_linear_fan_labels
#print axioms actual_spin_local_fan_labels_on_physical_tets
end
end EMClassification.Tod3.SpinObstruction