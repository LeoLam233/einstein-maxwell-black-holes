import integration_tod3.SpinActualModTwoSideLabelsFromTrueEdgeFanBoundary

/-! The missing local star at a 3D vertex is handled one dimension
down. On its actual simply connected (spherical or disk) link there
are only linear or closed edge fans. Integrate their true physical
closed-cell intersection cover over the link. This turns cyclic
edge parity into the local side function on *all* incident tets,
rather than assuming a side assignment at a vertex. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Function Filter
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {B Tet F:Type*} [TopologicalSpace B] [LocallyPathConnectedSpace B] [SimplyConnectedSpace B] [Fintype Tet]

theorem actual_spin_physical_cell_side_system_integrates_on_simply_connected_space
    (base:B) (K:Tet→Set B) (closed:∀t,IsClosed (K t)) (cover:∀x,∃t,x∈K t)
    (lo hi:F→Tet) (conn:∀x a b,x∈K a→x∈K b→Relation.ReflTransGen (actualSpinIncidentTetStep K lo hi x) a b)
    (U:B→Set B) (op:∀i,IsOpen (U i)) (inside:∀i,i∈U i)
    (p:Tet→B) (face:F→B) (pc:∀t,IsPreconnected (U (p t)))
    (inU:∀f,face f∈U (p (lo f))∩U (p (hi f))) (inK:∀f,face f∈K (lo f)∩K (hi f))
    (z:F→ZMod 2) (localSides:∀i,∃q:Tet→ZMod 2,∀f x,x∈U i→x∈K (lo f)→x∈K (hi f)→q (lo f)+q (hi f)=z f) :
    ∃q:Tet→ZMod 2,∀f,q (lo f)+q (hi f)=z f := by
  classical
  choose Q flip using localSides
  obtain ⟨A,AU,read⟩:=actual_spin_closed_physical_cells_build_true_intersection_sign_cover K closed cover lo hi conn U op inside z Q flip
  obtain ⟨a,la,glue⟩:=A.actual_global_trivialization base
  let r:=fun t=>a (p t) (p t)
  have con (t:Tet) (x:B) (h:x∈U (p t)) : a (p t) x=r t :=
    actual_discrete_charge_constant_on_true_connected_patch (A.U (p t)) (a (p t)) (la (p t))
      (AU (p t) |>.symm ▸ pc t) (AU (p t) |>.symm ▸ h) (A.mem_U _)
  refine ⟨fun t=>r t+Q (p t) t,?_⟩
  intro f
  let x:=face f
  have left:x∈U (p (lo f)):=(inU f).1
  have right:x∈U (p (hi f)):=(inU f).2
  have h:x∈A.U (p (lo f))∩A.U (p (hi f)):=by rw [AU,AU];exact inU f
  have eq:=glue (p (lo f)) (p (hi f)) x h
  rw [con _ _ left,con _ _ right,read _ _ x (inU f) (lo f) (inK f).1] at eq
  change r (lo f)+Q (p (lo f)) (lo f)+(r (hi f)+Q (p (hi f)) (hi f))=z f
  rw [eq,←flip (p (hi f)) f x right (inK f).1 (inK f).2]
  generalize r (lo f)=a₀
  generalize Q (p (lo f)) (lo f)=a₁
  generalize Q (p (hi f)) (lo f)=a₂
  generalize Q (p (hi f)) (hi f)=a₃
  change a₀+a₁+(a₀+(a₁+a₂)+a₃)=a₂+a₃
  rw [show a₀+a₁+(a₀+(a₁+a₂)+a₃)=(a₀+a₀)+(a₁+a₁)+(a₂+a₃) from by abel,
    ActualDualWalk.zmod_two_add_self,ActualDualWalk.zmod_two_add_self,zero_add,zero_add]

structure ActualSpinPhysicalFan {Tet F:Type*} (lo hi:F→Tet) (faces:Set F) where
  n:ℕ
  t:Fin (n+1)→Tet
  inj:Injective t
  e:Fin n→F
  wrap:Option F
  side:∀f∈faces,(∃i:Fin n,e i=f ∧ ((lo f=t i.castSucc ∧ hi f=t i.succ) ∨ (hi f=t i.castSucc ∧ lo f=t i.succ))) ∨
    (wrap=some f ∧ ((lo f=t (Fin.last n) ∧ hi f=t 0) ∨ (hi f=t (Fin.last n) ∧ lo f=t 0)))

theorem actual_spin_vertex_link_side_labels_from_its_genuine_linear_and_circular_edge_fans
    (base:B) (K:Tet→Set B) (closed:∀t,IsClosed (K t)) (cover:∀x,∃t,x∈K t)
    (lo hi:F→Tet) (conn:∀x a b,x∈K a→x∈K b→Relation.ReflTransGen (actualSpinIncidentTetStep K lo hi x) a b)
    (U:B→Set B) (op:∀i,IsOpen (U i)) (inside:∀i,i∈U i)
    (p:Tet→B) (face:F→B) (pc:∀t,IsPreconnected (U (p t)))
    (inU:∀f,face f∈U (p (lo f))∩U (p (hi f))) (inK:∀f,face f∈K (lo f)∩K (hi f))
    (fan:∀i,ActualSpinPhysicalFan lo hi {f|∃x,x∈U i ∧ x∈K (lo f) ∧ x∈K (hi f)})
    (z:F→ZMod 2) (cycle:∀i f,(fan i).wrap=some f→(∑j:Fin (fan i).n,z ((fan i).e j))+z f=0) :
    ∃q:Tet→ZMod 2,∀f,q (lo f)+q (hi f)=z f := by
  apply actual_spin_physical_cell_side_system_integrates_on_simply_connected_space base K closed cover lo hi conn U op inside p face pc inU inK z
  intro i
  obtain ⟨q,_,side⟩:=actual_spin_local_fan_labels_on_physical_tets lo hi z (fan i).n (fan i).t (fan i).inj
    (fan i).e (fan i).wrap _ (fan i).side (cycle i)
  exact ⟨q,fun f x u a b=>side f ⟨x,u,a,b⟩⟩

#print axioms actual_spin_physical_cell_side_system_integrates_on_simply_connected_space
#print axioms actual_spin_vertex_link_side_labels_from_its_genuine_linear_and_circular_edge_fans
end
end EMClassification.Tod3.SpinObstruction