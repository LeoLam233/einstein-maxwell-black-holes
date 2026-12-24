import integration_tod3.SpinActualMarkedNativeTetrahedraAndTheirFacesCarryTheOriginalQuaternionWithoutExtraCellPathData

namespace EMClassification.Tod3.SpinObstruction
open Set Function Filter SpinClifford
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000

/-- Real, labelled flags. Two occurrences in two different triangles/tetrahedra
are counted separately, including at a boundary link. -/
def actualSpinIncidenceFlags {F I E:Type*} (a:F→I→E) (e:E) := {q:F×I//a q.1 q.2=e}

theorem actual_spin_the_genuine_boundary_coefficient_counts_each_and_only_incident_flag
    {F I E:Type*} [Fintype F] [Fintype I] [DecidableEq E] (a:F→I→E) (e:E) (z:F→ZMod 2) :
    letI : Fintype (actualSpinIncidenceFlags a e):=inferInstanceAs (Fintype {q:F×I//a q.1 q.2=e})
    (∑f,z f*((∑j:I,Pi.single (a f j) (1:ZMod 2):E→ZMod 2) e))=∑q:actualSpinIncidenceFlags a e,z q.val.1 := by
  classical
  change (∑f,z f*((∑j:I,Pi.single (a f j) (1:ZMod 2):E→ZMod 2) e))=∑q:{q:F×I//a q.1 q.2=e},z q.val.1
  calc
    _=∑f,∑j:I,if a f j=e then z f else 0:=by
      apply Finset.sum_congr rfl
      intro f _
      rw [Finset.sum_apply,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj:a f j=e
      · rw [hj];simp
      · simp [hj,Ne.symm hj]
    _=∑p:F×I,if a p.1 p.2=e then z p.1 else 0:=(Fintype.sum_prod_type (fun p:F×I=>if a p.1 p.2=e then z p.1 else 0)).symm
    _=∑q:{q:F×I//a q.1 q.2=e},z q.val.1:=by
      rw [←Finset.sum_filter,←Finset.sum_subtype_eq_sum_filter]
      simp

theorem actual_spin_the_two_native_tetrahedra_on_an_inner_face_give_its_full_boundary_row
    {T F:Type*} [Fintype T] [Fintype F] [DecidableEq F] (face:T→Fin 4→F) (f:F)
    (lo hi:T) (side:Fin 2≃actualSpinIncidenceFlags face f)
    (left:(side 0).val.1=lo) (right:(side 1).val.1=hi) (z:T→ZMod 2) :
    actualSpinNativeTetrahedralBoundary face z f=z lo+z hi := by
  classical
  let _ : Fintype (actualSpinIncidenceFlags face f):=inferInstanceAs (Fintype {p:T×Fin 4//face p.1 p.2=f})
  calc
    _=∑q:actualSpinIncidenceFlags face f,z q.val.1:=actual_spin_the_genuine_boundary_coefficient_counts_each_and_only_incident_flag face f z
    _=∑j:Fin 2,z (side j).val.1:=(side.sum_comp (fun p=>z p.val.1)).symm
    _=z lo+z hi:=by rw [Fin.sum_univ_two,left,right]

def actualSpinGeometricEdgeOnTriangle {F V E:Type*} (v:F→Fin 3→V) (edge:V→V→E) (f:F) (j:Fin 3) : E:=
  ![edge (v f 0) (v f 1),edge (v f 1) (v f 2),edge (v f 0) (v f 2)] j

theorem actual_spin_the_original_edge_boundary_row_is_the_sum_of_exactly_its_true_incident_triangles
    {F V E:Type*} [Fintype F] [DecidableEq E] (v:F→Fin 3→V) (edge:V→V→E) (e:E) (z:F→ZMod 2) :
    let a:=actualSpinGeometricEdgeOnTriangle v edge
    letI : Fintype (actualSpinIncidenceFlags a e):=inferInstanceAs (Fintype {q:F×Fin 3//a q.1 q.2=e})
    actualSpinNativeTriangleBoundary v edge z e=∑q:actualSpinIncidenceFlags a e,z q.val.1 := by
  intro a
  change (∑f,z f*actualSpinNativeTriangleEdgeRow v edge f e)=_
  have row (f:F):actualSpinNativeTriangleEdgeRow v edge f=(∑j:Fin 3,Pi.single (a f j) (1:ZMod 2):E→ZMod 2):=by
    rw [Fin.sum_univ_three];rfl
  simp only [row]
  exact actual_spin_the_genuine_boundary_coefficient_counts_each_and_only_incident_flag a e z

#print axioms actual_spin_the_genuine_boundary_coefficient_counts_each_and_only_incident_flag
#print axioms actual_spin_the_two_native_tetrahedra_on_an_inner_face_give_its_full_boundary_row
#print axioms actual_spin_the_original_edge_boundary_row_is_the_sum_of_exactly_its_true_incident_triangles
end
end EMClassification.Tod3.SpinObstruction