import integration_tod3.SpinActualPhysicalQuaternionDefectEvaluatesToZeroOnEveryNativeTetrahedron

/-! Extract the signs on the nerve of real coordinate sets from the
cellular primitive. Only a physically overlapping increasing triple
needs a triangular face. The loop and reverse-edge defects are
read from the original continuous unit quaternions themselves. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Function SpinClifford PairedGeometry Tod4
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000

theorem actual_spin_single_and_pair_signs_come_from_the_same_physical_prelift
    {M J:Type*} [TopologicalSpace M] {A:ActualSpatialMetricAtlas M}
    (F:ActualC30RMarkedSpinPrelift A) (p:J→M)
    (smooth:∀a b,ContDiffOn ℝ ∞ (A.transition a b) (A.spinOverlap a b))
    (one:∀a,IsPreconnected (A.chart (p a)).source)
    (two:∀a b,IsPreconnected ((A.chart (p a)).source∩(A.chart (p b)).source)) :
    ∃(single:J→ZMod 2) (back:J→J→ZMod 2),
      (∀a x,x∈(A.chart (p a)).source→F.defect (p a) (p a) (p a) x=single a) ∧
      ∀a b x,x∈(A.chart (p a)).source→x∈(A.chart (p b)).source→F.defect (p a) (p b) (p a) x=back a b := by
  classical
  let U:=fun a b=>(A.chart (p a)).source∩(A.chart (p b)).source
  let sample:=fun a b=>if h:(U a b).Nonempty then h.choose else p a
  refine ⟨fun a=>F.defect (p a) (p a) (p a) (p a),fun a b=>F.defect (p a) (p b) (p a) (sample a b),?_,?_⟩
  · intro a x hx
    exact actual_spin_real_triple_defect_constant_between_physical_points F smooth _ _ _ _ (one a)
      (fun _ hm=>⟨hm,hm,hm⟩) _ _ hx (A.memSource _)
  · intro a b x ha hb
    have h:(U a b).Nonempty:=⟨x,ha,hb⟩
    have w:sample a b∈U a b:=by simpa only [sample,dite_eq_left h] using h.choose_spec
    exact actual_spin_real_triple_defect_constant_between_physical_points F smooth _ _ _ _ (two a b)
      (fun _ hm=>⟨hm.1,hm.2,hm.1⟩) _ _ ⟨ha,hb⟩ w

theorem actual_spin_original_cellular_coboundary_controls_each_true_increasing_triple
    {M J Face Edge:Type*} [TopologicalSpace M] [LinearOrder J] [Fintype Face] [DecidableEq Face] [DecidableEq Edge]
    {A:ActualSpatialMetricAtlas M} (P:ActualC30RMarkedSpinPrelift A) (p:J→M)
    (smooth:∀a b,ContDiffOn ℝ ∞ (A.transition a b) (A.spinOverlap a b))
    (tri:Face→Fin 3→M) (point:Face→M) (edge:J→J→Edge)
    (d₂:(Face→ZMod 2)→ₗ[ZMod 2](Edge→ZMod 2))
    (registration:∀i j k x,i < j→j < k→x∈(A.chart (p i)).source→x∈(A.chart (p j)).source→x∈(A.chart (p k)).source→
      ∃(f:Face) (V:Set M),tri f=![p i,p j,p k] ∧ IsPreconnected V ∧ x∈V ∧ point f∈V ∧
        (∀y∈V,y∈(A.chart (p i)).source∧y∈(A.chart (p j)).source∧y∈(A.chart (p k)).source) ∧
        d₂ (Pi.single f 1)=Pi.single (edge i j) 1+Pi.single (edge j k) 1+Pi.single (edge i k) 1)
    (β:(Edge→ZMod 2)→ₗ[ZMod 2]ZMod 2)
    (primitive:β.comp d₂=actualSpinFaceChargeLinear (fun f=>P.defect (tri f 0) (tri f 1) (tri f 2) (point f))) :
    let s:=fun a b=>β (Pi.single (edge a b) 1)
    ∀i j k x,i < j→j < k→x∈(A.chart (p i)).source→x∈(A.chart (p j)).source→x∈(A.chart (p k)).source→
      P.defect (p i) (p j) (p k) x=s j k+s i j+s i k := by
  intro s i j k x hij hjk hx hy hz
  obtain ⟨f,V,labels,connected,xx,ff,inside,row⟩:=registration i j k x hij hjk hx hy hz
  have transport:=actual_spin_real_triple_defect_constant_between_physical_points P smooth _ _ _ V connected inside x (point f) xx ff
  rw [transport]
  let d:=fun f=>P.defect (tri f 0) (tri f 1) (tri f 2) (point f)
  have h:β (d₂ (Pi.single f 1))=d f:=
    (congrArg (fun w: (Face→ZMod 2)→ₗ[ZMod 2]ZMod 2=>w (Pi.single f 1)) primitive).trans
      (actual_spin_real_face_charge_on_one_oriented_triangle d f)
  have mark:d f=P.defect (p i) (p j) (p k) (point f):=by dsimp only [d];rw [labels];rfl
  rw [row,map_add,map_add,mark] at h
  change _=β (Pi.single (edge j k) 1)+β (Pi.single (edge i j) 1)+β (Pi.single (edge i k) 1)
  rw [←h,add_comm (β (Pi.single (edge i j) 1))]

#print axioms actual_spin_single_and_pair_signs_come_from_the_same_physical_prelift
#print axioms actual_spin_original_cellular_coboundary_controls_each_true_increasing_triple
end
end EMClassification.Tod3.SpinObstruction