import integration_tod3.SpinActualRelativeCycleFromTrueCover

/-! Build the actual mod-two intersection cover on a finite truncation
directly from its local side labels. A neighboring point cannot belong
to a new tetrahedron since each of the finitely many tetrahedra is
closed. Labels agree along the connected incident face graph. Thus the
Čech transition is locally constant, even on edges and vertices. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {B Tet F:Type*} [TopologicalSpace B] [Fintype Tet]

def actualSpinIncidentTetStep (K:Tet→Set B) (lo hi:F→Tet) (x:B) (a b:Tet) : Prop :=
  x∈K a ∧ x∈K b ∧ ∃f,(a=lo f ∧ b=hi f) ∨ (a=hi f ∧ b=lo f)

theorem actual_spin_closed_physical_cells_build_true_intersection_sign_cover
    (K:Tet→Set B) (closed:∀t,IsClosed (K t)) (cover:∀x,∃t,x∈K t)
    (lo hi:F→Tet) (conn:∀x a b,x∈K a→x∈K b→Relation.ReflTransGen (actualSpinIncidentTetStep K lo hi x) a b)
    (U:B→Set B) (op:∀i,IsOpen (U i)) (inside:∀i,i∈U i)
    (z:F→ZMod 2) (q:B→Tet→ZMod 2)
    (flip:∀i f x,x∈U i→x∈K (lo f)→x∈K (hi f)→q i (lo f)+q i (hi f)=z f) :
    ∃A:ActualDiscreteOverlapCharge B (ZMod 2),(∀i,A.U i=U i) ∧
      ∀i j x,x∈U i∩U j→∀t,x∈K t→A.edge i j x=q i t+q j t := by
  classical
  choose k g using cover
  let e:=fun i j x=>q i (k x)+q j (k x)
  have stable (x:B) : ∀ᶠ y in 𝓝 x,∀t,y∈K t→x∈K t := by
    rw [eventually_all]
    intro t
    by_cases h:x∈K t
    · exact Eventually.of_forall fun _ _=>h
    · have ev : ∀ᶠ y in 𝓝 x,y∉K t := (closed t).isOpen_compl.mem_nhds h
      exact ev.mono fun _ hy h' =>False.elim (hy h')
  have swap (a b c d:ZMod 2) (h:a+b=c+d) : a+c=b+d := by
    calc
      _=(a+c)+(b+d)+(b+d) := by rw [add_assoc,ActualDualWalk.zmod_two_add_self,add_zero]
      _=((a+b)+(c+d))+(b+d) := by abel
      _=b+d := by rw [h,ActualDualWalk.zmod_two_add_self,zero_add]
  have step (i j x:B) (hx:x∈U i∩U j) (a b:Tet) (h:actualSpinIncidentTetStep K lo hi x a b) :
      q i a+q j a=q i b+q j b := by
    obtain ⟨ha,hb,f,h|h⟩:=h
    · obtain ⟨rfl,rfl⟩:=h
      exact swap _ _ _ _ ((flip i f x hx.1 ha hb).trans (flip j f x hx.2 ha hb).symm)
    · obtain ⟨rfl,rfl⟩:=h
      exact (swap _ _ _ _ ((flip i f x hx.1 hb ha).trans (flip j f x hx.2 hb ha).symm)).symm
  have walk (i j x:B) (hx:x∈U i∩U j) (a b:Tet) (p:Relation.ReflTransGen (actualSpinIncidentTetStep K lo hi x) a b) :
      q i a+q j a=q i b+q j b := by
    induction p with
    | refl => rfl
    | tail p h ih => exact ih.trans (step i j x hx _ _ h)
  have read (i j x:B) (hx:x∈U i∩U j) (a b:Tet) (ha:x∈K a) (hb:x∈K b) :=
    walk i j x hx a b (conn x a b ha hb)
  let A : ActualDiscreteOverlapCharge B (ZMod 2) := {
    U:=U,open_U:=op,mem_U:=inside,edge:=e
    reflexive:=fun i x _=>ActualDualWalk.zmod_two_add_self _
    continuousGerm:=by
      intro i j x hx
      exact (stable x).mono fun y hy=>read i j x hx (k y) (k x) (hy _ (g y)) (g x)
    cocycle:=by
      intro i j l x _
      change q i (k x)+q j (k x)+(q j (k x)+q l (k x))=q i (k x)+q l (k x)
      rw [show q i (k x)+q j (k x)+(q j (k x)+q l (k x))=(q j (k x)+q j (k x))+(q i (k x)+q l (k x)) from by abel,
        ActualDualWalk.zmod_two_add_self,zero_add] }
  exact ⟨A,fun _=>rfl,fun i j x hx t ht=>read i j x hx (k x) t (g x) ht⟩

#print axioms actual_spin_closed_physical_cells_build_true_intersection_sign_cover
end
end EMClassification.Tod3.SpinObstruction