import C30RSeatSpin.OriginalPhysicalEachTrueDualTriangleCutIsOneClosedDiskWithItsActualLevelAndEdgeBoundaryR3

/-! The planar convex model is the very same low block of each actual
triangle (not another realization of it). Its disk perimeter says either
one original vertex weight is zero or the same global cut reaches the
three-quarter level. -/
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

private theorem actual_three_coordinate_sum_with_its_written_support [Fintype K]
    (a b c : K) (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (w : K→ℝ) (off : ∀i∉({a,b,c}:Set K),w i=0) :
    (∑ i,w i)=w a+w b+w c := by
  classical
  have eq : (∑ i∈({a,b,c}:Finset K),w i)=(∑ i,w i) := by
    refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hi=>off i ?_)
    rintro (rfl|rfl|rfl) <;> exact hi (by simp)
  rw [Finset.sum_insert (by simp [ab,ac]),Finset.sum_insert (by simp [bc]),
    Finset.sum_singleton,←add_assoc] at eq
  exact eq.symm

private theorem actual_native_face_coordinate_writer_has_nonnegative_unit_weights
    (a b c : K) (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (z : ↥(D.nativeFaceCutPlanarBody a b c)) :
    nativeFaceCutCoordinate a b c z.val ∈ actualNativeAngularCoordinateSimplex ({a,b,c}:Set K) := by
  classical
  letI : Finite K := R.labelsFinite
  letI : Fintype K := Fintype.ofFinite K
  let w := nativeFaceCutCoordinate a b c z.val
  have p : w a=z.val.re := by simp [w,nativeFaceCutCoordinate]
  have q : w b=z.val.im := by simp [w,nativeFaceCutCoordinate,ab.symm]
  have r : w c=1-z.val.re-z.val.im := by simp [w,nativeFaceCutCoordinate,ac.symm,bc.symm]
  have off (i : K) (hi : i∉({a,b,c}:Set K)) : w i=0 := by
    have na : i≠a := fun h=>hi (Or.inl h)
    have nb : i≠b := fun h=>hi (Or.inr (Or.inl h))
    have nc : i≠c := fun h=>hi (Or.inr (Or.inr h))
    simp [w,nativeFaceCutCoordinate,na,nb,nc]
  have h := (D.native_face_body_mem a b c z.val).1 z.property
  apply (Set.ext_iff.mp
    (the_standard_same_label_angular_simplex_has_exactly_its_nonnegative_unit_weights_and_its_written_support
      ({a,b,c}:Set K)) w).2
  refine ⟨?_,?_,off⟩
  · intro i
    by_cases ti : i∈({a,b,c}:Set K)
    · rcases ti with rfl|rfl|rfl
      · rw [p]; exact h.1.1
      · rw [q]; exact h.1.2.1
      · rw [r]; exact h.1.2.2
    · rw [off i ti]
  · rw [actual_three_coordinate_sum_with_its_written_support a b c ab ac bc w off,p,q,r]
    ring

private theorem actual_native_face_coordinates_read_the_same_two_weights_and_the_true_third_without_change
    (a b c : K) (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (x : X) (hx : x∈R.nativeBarycentricCell ({a,b,c}:Set K)) :
    nativeFaceCutCoordinate a b c ⟨nativeCutWeight (R:=R) x a,nativeCutWeight (R:=R) x b⟩=
      nativeCutWeight (R:=R) x := by
  classical
  letI : Finite K := R.labelsFinite
  letI : Fintype K := Fintype.ofFinite K
  let w := nativeCutWeight (R:=R) x
  have data := nativeCutWeight_data (R:=R) hx
  have h := (actual_three_coordinate_sum_with_its_written_support a b c ab ac bc w data.2.2).symm.trans data.2.1
  funext i
  change nativeFaceCutCoordinate a b c ⟨w a,w b⟩ i=w i
  by_cases hi : i∈({a,b,c}:Set K)
  · rcases hi with h'|h'|h' <;> subst i
    · simp [nativeFaceCutCoordinate]
    · simp [nativeFaceCutCoordinate,ab.symm]
    · simp [nativeFaceCutCoordinate,ac.symm,bc.symm]
      linarith only [h]
  · have na : i≠a := fun h=>hi (Or.inl h)
    have nb : i≠b := fun h=>hi (Or.inr (Or.inl h))
    have nc : i≠c := fun h=>hi (Or.inr (Or.inr h))
    simpa only [nativeFaceCutCoordinate,if_neg na,if_neg nb,if_neg nc] using (data.2.2 i hi).symm

theorem the_same_actual_low_triangle_piece_has_its_own_round_disk_whose_rim_is_exactly_the_cut_level_and_original_face_edges
    (t : R.NativeClosedTriangle) :
    ∃ e : ActualAngularClosedDisk≃ₜ D.nativeTreeCutLowFaceRoom t,
      ∀ z : ActualAngularClosedDisk,z.val∈ActualAngularDiskRim↔
        (e z).val∈D.nativeTreeCutHigh ∨
          ∃i∈t.val,nativeCutWeight (R:=R) (e z).val i=0 := by
  classical
  letI : Finite K := R.labelsFinite
  letI : Fintype K := Fintype.ofFinite K
  obtain ⟨a,b,c,ab,ac,bc,shape⟩ := t.property.2
  let B := D.nativeFaceCutPlanarBody a b c
  let P := D.nativeTreeCutLowFaceRoom t
  let w := nativeCutWeight (R:=R)
  let read (x : X) : ℂ := ⟨w x a,w x b⟩
  have readC : Continuous read := by
    have ca : Continuous (fun x=>w x a) := (continuous_apply a).comp
      (continuous_subtype_val.comp R.sameCarrier.continuous)
    have cb : Continuous (fun x=>w x b) := (continuous_apply b).comp
      (continuous_subtype_val.comp R.sameCarrier.continuous)
    have identity : read=fun x=>(w x a:ℂ)+(w x b:ℂ)*Complex.I := by
      funext x
      apply Complex.ext <;> simp [read]
    rw [identity]
    fun_prop
  have same (x : ↥P) : nativeFaceCutCoordinate a b c (read x.val)=w x.val :=
    actual_native_face_coordinates_read_the_same_two_weights_and_the_true_third_without_change
      a b c ab ac bc x.val (shape ▸ x.property.1)
  have writeSimplex (z : ↥B) : nativeFaceCutCoordinate a b c z.val∈actualNativeAngularCoordinateSimplex t.val :=
    shape.symm ▸ D.actual_native_face_coordinate_writer_has_nonnegative_unit_weights a b c ab ac bc z
  let writeBase (z : ↥B) : (⋃s∈R.complex,actualNativeAngularCoordinateSimplex s) :=
    ⟨nativeFaceCutCoordinate a b c z.val,mem_iUnion.mpr ⟨t.val,mem_iUnion.mpr ⟨t.property.1,writeSimplex z⟩⟩⟩
  let write0 (z : ↥B) := R.sameCarrier.symm (writeBase z)
  have physicalRead (z : ↥B) : w (write0 z)=nativeFaceCutCoordinate a b c z.val := by
    change (R.sameCarrier (R.sameCarrier.symm (writeBase z))).val=_
    rw [R.sameCarrier.apply_symm_apply]
  have onP (z : ↥B) : write0 z∈P := by
    have h := (D.native_face_body_mem a b c z.val).1 z.property
    refine ⟨?_,?_⟩
    · change w (write0 z)∈actualNativeAngularCoordinateSimplex t.val
      rw [physicalRead]
      exact writeSimplex z
    · refine ⟨?_,?_⟩
      · intro i
        change w (write0 z) i≤(3:ℝ)/4
        rw [physicalRead]
        exact h.2.1 i
      · intro e pay
        change w (write0 z) (D.vertexStart e).val+w (write0 z) (D.vertexFinish e).val≤(3:ℝ)/4
        rw [physicalRead]
        exact h.2.2 ⟨e,pay⟩
  have onB (x : ↥P) : read x.val∈B := by
    apply (D.native_face_body_mem a b c (read x.val)).2
    have data := nativeCutWeight_data (R:=R) x.property.1
    have valueC := congrFun (same x) c
    have cv : 1-(read x.val).re-(read x.val).im=w x.val c := by
      show _=w x.val c
      simpa [nativeFaceCutCoordinate,ac.symm,bc.symm] using valueC
    refine ⟨⟨data.1 a,data.1 b,by rw [cv]; exact data.1 c⟩,?_ ,?_⟩
    · rw [same x]
      exact x.property.2.1
    · intro e
      rw [same x]
      exact x.property.2.2 e.val e.property
  have writeC : Continuous write0 := by
    apply R.sameCarrier.symm.continuous.comp
    apply Continuous.subtype_mk
    exact continuous_pi (fun i=>(native_face_coordinate_is_continuous a b c i).comp continuous_subtype_val)
  let A : B≃ₜ P := {
    toFun := fun z=>⟨write0 z,onP z⟩
    invFun := fun x=>⟨read x.val,onB x⟩
    left_inv := fun z=>by
      apply Subtype.ext
      change read (write0 z)=z.val
      apply Complex.ext
      · change w (write0 z) a=z.val.re
        rw [physicalRead]
        simp [nativeFaceCutCoordinate]
      · change w (write0 z) b=z.val.im
        rw [physicalRead]
        simp [nativeFaceCutCoordinate,ab.symm]
    right_inv := fun x=>by
      apply Subtype.ext
      apply R.sameCarrier.injective
      apply Subtype.ext
      change w (write0 ⟨read x.val,onB x⟩)=w x.val
      rw [physicalRead]
      exact same x
    continuous_toFun := writeC.subtype_mk _
    continuous_invFun := (readC.comp continuous_subtype_val).subtype_mk _ }
  obtain ⟨e,checkRim⟩ := D.the_actual_convex_low_face_body_is_a_closed_disk_with_exact_active_constraint_rim a b c
  refine ⟨e.trans A,fun z=>?_⟩
  rw [checkRim]
  let y := e z
  let x := write0 y
  have eqW := physicalRead y
  have ca : w x a=y.val.re := by rw [eqW]; simp [nativeFaceCutCoordinate]
  have cb : w x b=y.val.im := by rw [eqW]; simp [nativeFaceCutCoordinate,ab.symm]
  have cc : w x c=1-y.val.re-y.val.im := by rw [eqW]; simp [nativeFaceCutCoordinate,ac.symm,bc.symm]
  change (∃j,D.nativeFaceCutInequality a b c j y.val=0) ↔
    x∈D.nativeTreeCutHigh ∨ ∃i∈t.val,w x i=0
  constructor
  · rintro ⟨j,active⟩
    rcases j with j|j
    · apply Or.inr
      rw [shape]
      fin_cases j
      · refine ⟨a,Or.inl rfl,?_⟩
        have pay : -y.val.re=0 := active
        rw [ca]
        linarith only [pay]
      · refine ⟨b,Or.inr (Or.inl rfl),?_⟩
        have pay : -y.val.im=0 := active
        rw [cb]
        linarith only [pay]
      · refine ⟨c,Or.inr (Or.inr rfl),?_⟩
        have pay : y.val.re+y.val.im-1=0 := active
        rw [cc]
        linarith only [pay]
    · apply Or.inl
      rcases j with i|ed
      · refine Or.inl ⟨i,?_⟩
        change (3:ℝ)/4≤w x i
        rw [eqW]
        simp only [nativeFaceCutInequality] at active
        linarith only [active]
      · refine Or.inr ⟨ed.val,ed.property,?_⟩
        change (3:ℝ)/4≤w x (D.vertexStart ed.val).val+w x (D.vertexFinish ed.val).val
        rw [eqW]
        simp only [nativeFaceCutInequality] at active
        linarith only [active]
  · rintro (high|⟨i,inside,zero⟩)
    · have holds := (onP y).2
      rcases high with ⟨i,h⟩|⟨ed,paid,h⟩
      · refine ⟨.inr (.inl i),?_⟩
        have e₀ : w x i=(3:ℝ)/4 := le_antisymm (holds.1 i) h
        change nativeFaceCutCoordinate a b c y.val i-(3:ℝ)/4=0
        rw [←eqW,e₀,sub_self]
      · refine ⟨.inr (.inr ⟨ed,paid⟩),?_⟩
        have e₀ : D.nativeCutWireWeight x ed=(3:ℝ)/4 := le_antisymm (holds.2 ed paid) h
        change nativeFaceCutCoordinate a b c y.val (D.vertexStart ed).val+
          nativeFaceCutCoordinate a b c y.val (D.vertexFinish ed).val-(3:ℝ)/4=0
        rw [←eqW]
        exact sub_eq_zero.mpr e₀
    · rw [shape] at inside
      rcases inside with rfl|rfl|rfl
      · refine ⟨.inl 0,?_⟩
        change -y.val.re=0
        rw [←ca,zero,neg_zero]
      · refine ⟨.inl 1,?_⟩
        change -y.val.im=0
        rw [←cb,zero,neg_zero]
      · refine ⟨.inl 2,?_⟩
        change y.val.re+y.val.im-1=0
        linarith only [cc,zero]

end ActualNativeAngularTreeCotree
#print axioms ActualNativeAngularTreeCotree.the_same_actual_low_triangle_piece_has_its_own_round_disk_whose_rim_is_exactly_the_cut_level_and_original_face_edges
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
