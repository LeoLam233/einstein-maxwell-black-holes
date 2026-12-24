import integration_tod3.SpinActualPhysicalBarycentricCoreDeterminesTheNerveFacesAndTheirThreeRealBoundaryEdges

/-! Build the actual simplicial boundary maps from the marked
triangles and the four true faces of each tetrahedron. In the
boundary of its boundary all six original edges occur twice, even
when their coordinates are read in a larger half/double atlas. The
chain identity required by the geometric spin calculation follows
for every chain, not just each individual tetrahedron. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Function
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {T F J E:Type*} [Fintype T] [Fintype F] [DecidableEq F] [DecidableEq E]

def actualSpinNativeTetrahedralBoundary (face:T→Fin 4→F) : (T→ZMod 2)→ₗ[ZMod 2](F→ZMod 2) where
  toFun z:=fun f=>∑t,z t*((∑j:Fin 4,Pi.single (face t j) (1:ZMod 2):F→ZMod 2) f)
  map_add' a b:=by ext e;simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' c z:=by ext e;simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc,Finset.mul_sum]

omit [Fintype F] in
theorem actual_spin_one_physical_tetrahedron_generates_exactly_its_original_four_faces [DecidableEq T]
    (face:T→Fin 4→F) (t:T) : actualSpinNativeTetrahedralBoundary face (Pi.single t 1)=∑j:Fin 4,Pi.single (face t j) 1 := by
  ext f
  change (∑a,(Pi.single t (1:ZMod 2):T→ZMod 2) a*((∑j:Fin 4,Pi.single (face a j) (1:ZMod 2):F→ZMod 2) f))=_
  simp [Pi.single_apply,ite_mul]

theorem actual_spin_four_native_faces_force_boundary_squared_zero_on_the_full_marked_chain
    [DecidableEq T] (vert:T→Fin 4→J) (face:T→Fin 4→F) (tri:F→Fin 3→J) (edge:J→J→E)
    (ordered:∀t j,tri (face t j)=actualSpinTetrahedronFaceVertices (vert t) j) (z:T→ZMod 2) :
    actualSpinNativeTriangleBoundary tri edge (actualSpinNativeTetrahedralBoundary face z)=0 := by
  have single (t:T) : actualSpinNativeTriangleBoundary tri edge (actualSpinNativeTetrahedralBoundary face (Pi.single t 1))=0:=by
    rw [actual_spin_one_physical_tetrahedron_generates_exactly_its_original_four_faces,map_sum]
    simp only [actual_spin_single_native_triangle_has_its_three_specific_marked_edges,actualSpinNativeTriangleEdgeRow,ordered,Fin.sum_univ_four]
    funext w
    let e:=fun i j:Fin 4=>(Pi.single (edge (vert t i) (vert t j)) (1:ZMod 2):E→ZMod 2) w
    change (e 1 2+e 2 3+e 1 3)+(e 0 2+e 2 3+e 0 3)+(e 0 1+e 1 3+e 0 3)+(e 0 1+e 1 2+e 0 2)=0
    calc
      _=(e 0 1+e 0 1)+(e 0 2+e 0 2)+(e 0 3+e 0 3)+(e 1 2+e 1 2)+(e 1 3+e 1 3)+(e 2 3+e 2 3):=by abel
      _=0:=by simp only [ActualDualWalk.zmod_two_add_self,add_zero]
  have full:(∑t,z t • Pi.single t (1:ZMod 2))=z:=by
    funext t
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [←full]
  simp only [map_sum,map_smul,single,smul_zero,Finset.sum_const_zero]

#print axioms actual_spin_one_physical_tetrahedron_generates_exactly_its_original_four_faces
#print axioms actual_spin_four_native_faces_force_boundary_squared_zero_on_the_full_marked_chain
end
end EMClassification.Tod3.SpinObstruction