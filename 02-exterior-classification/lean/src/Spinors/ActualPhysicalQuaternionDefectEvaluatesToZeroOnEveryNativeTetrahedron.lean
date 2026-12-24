import integration_tod3.SpinActualPhysicalVertexLinksGiveTheRelativeCycleAndObstructionOnOriginalCore
import integration_tod3.SpinActualMarkedDefectTripleGerm

/-! The cellular obstruction is the defect of actual quaternion lifts.
Its four face values may be read at different physical points. Connected
triple overlaps transport them to a common tetrahedron point, where
quaternion associativity proves dφ=0. No abstract cocycle is presumed. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Filter Function SpinClifford Tod4 PairedGeometry
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem actual_spin_real_triple_defect_constant_between_physical_points
    {M:Type*} [TopologicalSpace M] {A:ActualSpatialMetricAtlas M} (F:ActualC30RMarkedSpinPrelift A)
    (smooth:∀p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (p q r:M) (U:Set M) (C:IsPreconnected U)
    (incl:∀x∈U,x∈(A.chart p).source ∧ x∈(A.chart q).source ∧ x∈(A.chart r).source)
    (x y:M) (hx:x∈U) (hy:y∈U) : F.defect p q r x=F.defect p q r y := by
  apply actual_discrete_charge_constant_on_true_connected_patch U (F.defect p q r) _ C hx hy
  intro a ha
  obtain ⟨hp,hq,hr⟩:=incl a ha
  let e:=A.chart p
  have pq:e a∈A.spinOverlap p q:=⟨e.map_source hp,by change e.symm (e a)∈(A.chart q).source;rwa [e.left_inv hp]⟩
  have pr:e a∈A.spinOverlap p r:=⟨e.map_source hp,by change e.symm (e a)∈(A.chart r).source;rwa [e.left_inv hp]⟩
  have gh:=(F.actual_defect_locally_constant_on_true_triple smooth pq pr).comp_tendsto (e.continuousAt hp)
  filter_upwards [gh,e.open_source.eventually_mem hp] with b h hb
  change F.defect p q r (e.symm (e b))=F.defect p q r (e.symm (e a)) at h
  rwa [e.left_inv hb,e.left_inv hp] at h

def actualSpinTetrahedronFaceVertices {M:Type*} (a:Fin 4→M) : Fin 4→Fin 3→M :=
  ![![a 1,a 2,a 3],![a 0,a 2,a 3],![a 0,a 1,a 3],![a 0,a 1,a 2]]

def actualSpinFaceChargeLinear {I:Type*} [Fintype I] (w:I→ZMod 2) : (I→ZMod 2)→ₗ[ZMod 2]ZMod 2 where
  toFun z:=∑i,z i*w i
  map_add' a b:=by simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' a z:=by change (∑i,(a*z i)*w i)=a*(∑i,z i*w i);simp only [Finset.mul_sum,mul_assoc]

theorem actual_spin_real_face_charge_on_one_oriented_triangle
    {I:Type*} [Fintype I] [DecidableEq I] (w:I→ZMod 2) (j:I) :
    actualSpinFaceChargeLinear w (Pi.single j 1)=w j := by
  change (∑i,(Pi.single j (1:ZMod 2):I→ZMod 2) i*w i)=w j
  simp [Pi.single_apply,ite_mul]

theorem actual_spin_coboundary_of_the_true_quaternion_obstruction_vanishes_on_all_tetrahedral_chains
    {M T F:Type*} [TopologicalSpace M] [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]
    {A:ActualSpatialMetricAtlas M} (L:ActualC30RMarkedSpinPrelift A)
    (smooth:∀p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (vertex:T→Fin 4→M) (face:T→Fin 4→F) (tri:F→Fin 3→M) (point:F→M) (middle:T→M) (cell:T→Fin 4→Set M)
    (ordered:∀t j,tri (face t j)=actualSpinTetrahedronFaceVertices (vertex t) j)
    (connected:∀t j,IsPreconnected (cell t j))
    (ends:∀t j,point (face t j)∈cell t j ∧ middle t∈cell t j)
    (covers:∀t j x,x∈cell t j→∀i,x∈(A.chart (tri (face t j) i)).source)
    (d₃:(T→ZMod 2)→ₗ[ZMod 2](F→ZMod 2))
    (inc:∀t,d₃ (Pi.single t 1)=∑i:Fin 4,Pi.single (face t i) 1) :
    let c:=fun f=>L.defect (tri f 0) (tri f 1) (tri f 2) (point f)
    ∀z,actualSpinFaceChargeLinear c (d₃ z)=0 := by
  intro c
  have row (t:T) : actualSpinFaceChargeLinear c (d₃ (Pi.single t 1))=0 := by
    let a:=vertex t
    let x:=middle t
    have hold (j:Fin 4) : c (face t j)=L.defect (actualSpinTetrahedronFaceVertices a j 0)
        (actualSpinTetrahedronFaceVertices a j 1) (actualSpinTetrahedronFaceVertices a j 2) x := by
      have h:=actual_spin_real_triple_defect_constant_between_physical_points L smooth (tri (face t j) 0) (tri (face t j) 1)
        (tri (face t j) 2) (cell t j) (connected t j) (fun b hb=>⟨covers t j b hb 0,covers t j b hb 1,covers t j b hb 2⟩)
        (point (face t j)) x (ends t j).1 (ends t j).2
      change L.defect (tri (face t j) 0) (tri (face t j) 1) (tri (face t j) 2) (point (face t j))=_
      exact h.trans (by rw [ordered])
    have inC (j:Fin 4) (i:Fin 3) : x∈(A.chart (actualSpinTetrahedronFaceVertices a j i)).source := by
      have h:=covers t j x (ends t j).2 i
      rw [ordered] at h;exact h
    have cr:=L.defect_true_marked_cocycle (inC 1 0) (inC 0 0) (inC 0 1) (inC 0 2)
    let y₀:=L.defect (a 1) (a 2) (a 3) x
    let y₁:=L.defect (a 0) (a 2) (a 3) x
    let y₂:=L.defect (a 0) (a 1) (a 3) x
    let y₃:=L.defect (a 0) (a 1) (a 2) x
    change y₃+y₁=y₀+y₂ at cr
    rw [inc,map_sum]
    simp only [actual_spin_real_face_charge_on_one_oriented_triangle,hold,Fin.sum_univ_four]
    change y₀+y₁+y₂+y₃=0
    rw [show y₀+y₁+y₂+y₃=(y₀+y₂)+(y₃+y₁) by abel,cr,ActualDualWalk.zmod_two_add_self]
  intro z
  have e:(∑t,z t • Pi.single t (1:ZMod 2))=z := by
    funext t
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
    simp [mul_ite]
  calc
    _=actualSpinFaceChargeLinear c (d₃ (∑t,z t • Pi.single t 1)):=congrArg (fun w=>actualSpinFaceChargeLinear c (d₃ w)) e.symm
    _=0:=by simp only [map_sum,map_smul,row,smul_zero,Finset.sum_const_zero]

#print axioms actual_spin_real_triple_defect_constant_between_physical_points
#print axioms actual_spin_coboundary_of_the_true_quaternion_obstruction_vanishes_on_all_tetrahedral_chains
end
end EMClassification.Tod3.SpinObstruction