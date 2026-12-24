import C30RSeatSpin.OriginalPhysicalTheSameLowAngularDiskRosterMeetsExactlyAlongItsActualDualTreeAndHasNoTripleContacts

/-! The low middle contact of an actual dual edge is its genuine closed
interval, with its affine weight as the exact parameter. Every containing
low face then has to be one of this same edge's two original triangles. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Filter Metric Topology
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false
universe u
variable {X K : Type u} [TopologicalSpace X]
variable {R : ActualOriginalAngularFiniteSimplicialRealization K X}
namespace ActualNativeAngularTreeCotree
variable (D : ActualNativeAngularTreeCotree R)

def actualDualMiddleSeam (e : R.RealUnorientedEdge) : Set X :=
  R.nativeBarycentricCell e.val ∩
    (fun x=>nativeCutWeight (R:=R) x (D.vertexStart e).val) ⁻¹' Icc (1/4:ℝ) (3/4)

theorem both_actual_vertex_weights_on_the_same_native_closed_edge_add_to_one
    (e : R.RealUnorientedEdge) {x : X} (hx : x∈R.nativeBarycentricCell e.val) :
    nativeCutWeight (R:=R) x (D.vertexStart e).val+
      nativeCutWeight (R:=R) x (D.vertexFinish e).val=1 := by
  classical
  letI : Finite K := R.labelsFinite
  letI : Fintype K := Fintype.ofFinite K
  let a := (D.vertexStart e).val
  let b := (D.vertexFinish e).val
  let w := nativeCutWeight (R:=R) x
  have ab : a≠b := fun h=>D.vertexDistinct e (Subtype.ext h)
  have shape : e.val=({a,b}:Set K) := D.vertexExact e
  have d := nativeCutWeight_data (R:=R) hx
  have eq : (∑i∈({a,b}:Finset K),w i)=(∑i,w i) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ no
    apply d.2.2
    rw [shape]
    intro k
    change i=a∨i=b at k
    rcases k with h|h <;> exact no (by simp [h])
  rw [Finset.sum_insert (by simp [ab]),Finset.sum_singleton] at eq
  exact eq.trans d.2.1

theorem same_actual_dual_edge_has_its_old_middle_interval_homeomorphism_with_the_exact_physical_start_weight
    (e : R.RealUnorientedEdge) :
    ∃ g : Icc (1/4:ℝ) (3/4)≃ₜ D.actualDualMiddleSeam e,
      ∀ t,nativeCutWeight (R:=R) (g t).val (D.vertexStart e).val=t.val := by
  classical
  letI : Finite K := R.labelsFinite
  letI : Fintype K := Fintype.ofFinite K
  let a := (D.vertexStart e).val
  let b := (D.vertexFinish e).val
  let w := nativeCutWeight (R:=R)
  let I : Set ℝ := Icc (1/4:ℝ) (3/4)
  let S := D.actualDualMiddleSeam e
  have ab : a≠b := fun h=>D.vertexDistinct e (Subtype.ext h)
  have shape : e.val=({a,b}:Set K) := D.vertexExact e
  let q (s : ↥I) : K→ℝ := s.val • actualNativeWireCoordinateUnit a+
    (1-s.val) • actualNativeWireCoordinateUnit b
  have pa (s : ↥I) : q s a=s.val := by
    simp [q,actualNativeWireCoordinateUnit_self,actualNativeWireCoordinateUnit_of_ne ab]
  have pb (s : ↥I) : q s b=1-s.val := by
    simp [q,actualNativeWireCoordinateUnit_self,actualNativeWireCoordinateUnit_of_ne ab.symm]
  have off (s : ↥I) (i : K) (hi : i∉e.val) : q s i=0 := by
    have na : i≠a := fun h=>hi (by rw [D.vertexExact]; exact Or.inl h)
    have nb : i≠b := fun h=>hi (by rw [D.vertexExact]; exact Or.inr h)
    simp [q,actualNativeWireCoordinateUnit_of_ne na,actualNativeWireCoordinateUnit_of_ne nb]
  have pay (s : ↥I) : q s∈actualNativeAngularCoordinateSimplex e.val := by
    apply (Set.ext_iff.mp
      (the_standard_same_label_angular_simplex_has_exactly_its_nonnegative_unit_weights_and_its_written_support e.val)
      (q s)).2
    refine ⟨?_,?_,off s⟩
    · intro i
      by_cases hi : i∈e.val
      · rw [D.vertexExact] at hi
        change i=a∨i=b at hi
        rcases hi with h|h
        · rw [h,pa]
          linarith only [s.property.1]
        · rw [h,pb]
          linarith only [s.property.2]
      · rw [off s i hi]
    · have eq : (∑i∈({a,b}:Finset K),q s i)=(∑i,q s i) := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ no
        apply off
        rw [shape]
        intro k
        change i=a∨i=b at k
        rcases k with h|h <;> exact no (by simp [h])
      rw [←eq,Finset.sum_insert (by simp [ab]),Finset.sum_singleton,pa,pb]
      ring
  let read (s : ↥I) : (⋃t∈R.complex,actualNativeAngularCoordinateSimplex t) :=
    ⟨q s,mem_iUnion.mpr ⟨e.val,mem_iUnion.mpr ⟨e.property.1,pay s⟩⟩⟩
  let f (s : ↥I) := R.sameCarrier.symm (read s)
  have weight (s : ↥I) : w (f s)=q s := by
    change (R.sameCarrier (R.sameCarrier.symm (read s))).val=q s
    rw [R.sameCarrier.apply_symm_apply]
  have live (s : ↥I) : f s∈S := by
    change w (f s)∈actualNativeAngularCoordinateSimplex e.val ∧ w (f s) a∈I
    rw [weight,pa]
    exact ⟨pay s,s.property⟩
  let d (x : ↥S) : ↥I := ⟨w x.val a,x.property.2⟩
  have fc : Continuous f := by
    apply R.sameCarrier.symm.continuous.comp
    apply Continuous.subtype_mk
    dsimp [q]
    fun_prop
  let g : ↥I≃ₜ ↥S := {
    toFun := fun s=>⟨f s,live s⟩
    invFun := d
    left_inv := fun s=>Subtype.ext (by change w (f s) a=s.val; rw [weight,pa])
    right_inv := fun x=>by
      apply Subtype.ext
      apply R.sameCarrier.injective
      apply Subtype.ext
      change w (f (d x))=w x.val
      rw [weight]
      funext i
      by_cases hi : i∈e.val
      · rw [D.vertexExact] at hi
        change i=a∨i=b at hi
        rcases hi with h|h
        · rw [h,pa]
        · rw [h,pb]
          change 1-w x.val a=w x.val b
          linarith only [D.both_actual_vertex_weights_on_the_same_native_closed_edge_add_to_one e x.property.1]
      · rw [off (d x) i hi]
        exact ((nativeCutWeight_data (R:=R) x.property.1).2.2 i hi).symm
    continuous_toFun := fc.subtype_mk _
    continuous_invFun := ((continuous_apply a).comp
      (continuous_subtype_val.comp (R.sameCarrier.continuous.comp continuous_subtype_val))).subtype_mk _ }
  exact ⟨g,fun s=>by change w (f s) a=s.val; rw [weight,pa]⟩

theorem each_actual_middle_interval_can_touch_only_its_two_native_faces
    (e : R.RealUnorientedEdge) {x : X} (hx : x∈D.actualDualMiddleSeam e)
    (t : R.NativeClosedTriangle) (xt : x∈R.nativeBarycentricCell t.val) :
    t=D.faceFirst e ∨ t=D.faceSecond e := by
  have positiveA : 0<nativeCutWeight (R:=R) x (D.vertexStart e).val :=
    (show (0:ℝ)<1/4 by norm_num).trans_le hx.2.1
  have positiveB : 0<nativeCutWeight (R:=R) x (D.vertexFinish e).val := by
    have sum := D.both_actual_vertex_weights_on_the_same_native_closed_edge_add_to_one e hx.1
    have h := hx.2.2
    change nativeCutWeight (R:=R) x (D.vertexStart e).val≤(3:ℝ)/4 at h
    linarith only [sum,h]
  have a := R.nativePositiveLabel_is_in_every_true_simplex_carrier xt positiveA
  have b := R.nativePositiveLabel_is_in_every_true_simplex_carrier xt positiveB
  apply (D.faceExact e t).1
  rw [D.vertexExact]
  rintro j (rfl|rfl)
  · exact a
  · exact b

theorem there_are_no_three_distinct_actual_low_disks_through_any_one_physical_point
    (t u v : R.NativeClosedTriangle) (tu : t≠u) (tv : t≠v) (uv : u≠v)
    {x : X} (tx : x∈D.nativeTreeCutLowFaceRoom t) (ux : x∈D.nativeTreeCutLowFaceRoom u)
    (vx : x∈D.nativeTreeCutLowFaceRoom v) : False := by
  obtain ⟨e,_,order,hit,lower,upper⟩ :=
    (D.the_same_two_distinct_actual_low_face_disks_meet_exactly_along_their_own_dual_middle_edge t u tu x).1 ⟨tx,ux⟩
  rcases D.each_actual_middle_interval_can_touch_only_its_two_native_faces e ⟨hit,lower,upper⟩ v vx.1 with h|h
  · exact order.elim (fun p=>tv (p.1.trans h.symm)) (fun p=>uv (p.2.trans h.symm))
  · exact order.elim (fun p=>uv (p.2.trans h.symm)) (fun p=>tv (p.1.trans h.symm))

end ActualNativeAngularTreeCotree
#print axioms ActualNativeAngularTreeCotree.same_actual_dual_edge_has_its_old_middle_interval_homeomorphism_with_the_exact_physical_start_weight
#print axioms ActualNativeAngularTreeCotree.there_are_no_three_distinct_actual_low_disks_through_any_one_physical_point
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
