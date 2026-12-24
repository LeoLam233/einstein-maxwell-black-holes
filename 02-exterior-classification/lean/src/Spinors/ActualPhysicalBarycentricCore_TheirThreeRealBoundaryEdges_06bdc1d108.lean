import integration_tod3.SpinActualBarycentricCoreStarsStayContractibleOnTheNoncompactPhysicalCollars
import integration_tod3.SpinActualTruePrimitiveBuildsTheSameGlobalSmoothSpinLiftAndOriginalVolume

/-! The increasing nerve triangles, their actual marked point and
their three boundary edges are constructed, not supplied. A common
star lifts all the way through the unbounded original collars, but
its face and the sample used to evaluate the quaternion defect live
on the triangulated physical core. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Function Tod4 SpinClifford
open scoped Topology BigOperators unitInterval ContinuousMap
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {J:Type*} [Fintype J] [LinearOrder J]

abbrev ActualSpinPhysicalNerveTriangle (K:Set (Finset J)) :=
  {a:J×J×J // a.1<a.2.1 ∧ a.2.1<a.2.2 ∧ ∃s∈K,({a.1,a.2.1,a.2.2}:Finset J)⊆s}

def actualSpinNerveFaceVertices {K:Set (Finset J)} (a:ActualSpinPhysicalNerveTriangle K) : Fin 3→J:=
  ![a.val.1,a.val.2.1,a.val.2.2]

def actualSpinNerveCenterOnTheCore {K:Set (Finset J)} (a:ActualSpinPhysicalNerveTriangle K) :
    actualSpinBarycentricUnderlying K := by
  let t:Finset J:={a.val.1,a.val.2.1,a.val.2.2}
  have non:t.Nonempty:=Finset.insert_nonempty ..
  have simplex:actualSpinPhysicalFaceBarycenter t∈actualSpinClosedBarycentricSimplex t:=
    (actual_spin_the_barycenter_of_the_actual_face_is_positive_unit_mass_and_supported_on_it t non).1
  refine ⟨actualSpinPhysicalFaceBarycenter t,?_⟩
  obtain ⟨s,hs,sub⟩:=a.property.2.2
  exact ⟨s,hs,simplex.1,simplex.2.1,fun j hj=>simplex.2.2 j (fun je=>hj (sub je))⟩

def actualSpinNativeTriangleEdgeRow {Face Edge:Type*} [DecidableEq Edge] (i:Face→Fin 3→J) (edge:J→J→Edge)
    (f:Face) : Edge→ZMod 2:=
  Pi.single (edge (i f 0) (i f 1)) 1+Pi.single (edge (i f 1) (i f 2)) 1+Pi.single (edge (i f 0) (i f 2)) 1

def actualSpinNativeTriangleBoundary {Face Edge:Type*} [Fintype Face] [DecidableEq Edge] (i:Face→Fin 3→J) (edge:J→J→Edge) :
    (Face→ZMod 2)→ₗ[ZMod 2](Edge→ZMod 2) where
  toFun z:=fun e=>∑f,z f*actualSpinNativeTriangleEdgeRow i edge f e
  map_add' a b:=by ext e;simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' c z:=by ext e;simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc,Finset.mul_sum]

omit [Fintype J] [LinearOrder J] in
theorem actual_spin_single_native_triangle_has_its_three_specific_marked_edges
    {Face Edge:Type*} [Fintype Face] [DecidableEq Face] [DecidableEq Edge]
    (i:Face→Fin 3→J) (edge:J→J→Edge) (f:Face) :
    actualSpinNativeTriangleBoundary i edge (Pi.single f 1)=actualSpinNativeTriangleEdgeRow i edge f := by
  ext e
  simp [actualSpinNativeTriangleBoundary,Pi.single_apply,ite_mul]

theorem actual_spin_the_increasing_nerve_triples_are_exactly_true_core_triangles_with_their_original_boundary_reads
    {X C:Type*} [TopologicalSpace X] [TopologicalSpace C]
    (r:ContinuousMap X C) (inc:ContinuousMap C X) (right:∀y,r (inc y)=y) (F:(ContinuousMap.id X).Homotopy (inc.comp r))
    (fixed:∀t x,r (F (t,x))=r x) (K:Set (Finset J)) (e:C≃ₜactualSpinBarycentricUnderlying K)
    (A:ActualSpatialMetricAtlas X) (owner:J→X) (mark:∀j,(A.chart (owner j)).source=r ⁻¹' actualSpinPhysicalOpenStar K e {j}) :
    let nf:=ActualSpinPhysicalNerveTriangle K
    letI : Fintype nf:=Fintype.ofFinite nf
    letI : DecidableEq nf:=Classical.decEq nf
    let tri:=fun f:nf=>owner ∘ actualSpinNerveFaceVertices f
    let point:=fun f:nf=>inc (e.symm (actualSpinNerveCenterOnTheCore f))
    let edge:=fun i j:J=>(i,j)
    let d₂:=actualSpinNativeTriangleBoundary (fun f:nf=>actualSpinNerveFaceVertices f) edge
    ∀i j k x,i<j→j<k→x∈(A.chart (owner i)).source→x∈(A.chart (owner j)).source→x∈(A.chart (owner k)).source→
      ∃(f:nf) (V:Set X),tri f=![owner i,owner j,owner k] ∧ IsPreconnected V ∧ x∈V ∧ point f∈V ∧
        (∀y∈V,y∈(A.chart (owner i)).source∧y∈(A.chart (owner j)).source∧y∈(A.chart (owner k)).source) ∧
        d₂ (Pi.single f 1 : nf→ZMod 2)=(Pi.single (edge i j) 1 : (J×J)→ZMod 2)+(Pi.single (edge j k) 1 : (J×J)→ZMod 2)+(Pi.single (edge i k) 1 : (J×J)→ZMod 2) := by
  classical
  intro nf tri point edge d₂ i j k x hij hjk xi xj xk
  let _ : Fintype nf:=Fintype.ofFinite nf
  let _ : DecidableEq nf:=Classical.decEq nf
  let t:Finset J:={i,j,k}
  let V:=r ⁻¹' actualSpinPhysicalOpenStar K e t
  have read (a:J) (y:X) : y∈(A.chart (owner a)).source ↔ 0<(e (r y)).val a:=by rw [mark];simp [actualSpinPhysicalOpenStar]
  have iff (y:X) : y∈V ↔ 0<(e (r y)).val i ∧ 0<(e (r y)).val j ∧ 0<(e (r y)).val k:=by simp [V,t,actualSpinPhysicalOpenStar]
  have xpos:0<(e (r x)).val i ∧ 0<(e (r x)).val j ∧ 0<(e (r x)).val k:=⟨(read i x).mp xi,(read j x).mp xj,(read k x).mp xk⟩
  have mem:x∈V:=(iff x).mpr xpos
  obtain ⟨s,hs,hx⟩:=(e (r x)).property
  have sub:t⊆s:=by
    intro a ha;by_contra no
    exact (mem a ha).ne' (hx.2.2 a no)
  let f:nf:=⟨(i,j,k),hij,hjk,s,hs,sub⟩
  have n:t.Nonempty:=Finset.insert_nonempty ..
  obtain ⟨_,ct,_,_⟩:=actual_spin_marked_barycentric_stars_stay_genuine_good_domains_on_the_full_noncompact_collared_exterior r inc right F fixed K e t n ⟨x,mem⟩
  let _ : ContractibleSpace V:=ct
  have connected:IsPreconnected V:=isPreconnected_iff_preconnectedSpace.mpr inferInstance
  have pointmem:point f∈V:=by
    change ∀l∈t,0<(e (r (inc (e.symm (actualSpinNerveCenterOnTheCore f))))).val l
    rw [right,e.apply_symm_apply]
    exact (actual_spin_the_barycenter_of_the_actual_face_is_positive_unit_mass_and_supported_on_it t n).2
  refine ⟨f,V,?_,connected,mem,pointmem,?_,?_⟩
  · funext a;fin_cases a <;> rfl
  · intro y hy
    exact ⟨(read i y).mpr ((iff y).mp hy).1,(read j y).mpr ((iff y).mp hy).2.1,(read k y).mpr ((iff y).mp hy).2.2⟩
  · change actualSpinNativeTriangleBoundary (fun a:nf=>actualSpinNerveFaceVertices a) edge (Pi.single f 1)=_
    rw [actual_spin_single_native_triangle_has_its_three_specific_marked_edges]
    rfl

#print axioms actual_spin_single_native_triangle_has_its_three_specific_marked_edges
#print axioms actual_spin_the_increasing_nerve_triples_are_exactly_true_core_triangles_with_their_original_boundary_reads
end
end EMClassification.Tod3.SpinObstruction