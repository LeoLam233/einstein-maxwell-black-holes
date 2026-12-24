import C30RSeatSpin.OriginalPhysicalTheSameNativeBarycentricCellHasItsOwnContinuousStraightPathsAndRewritesThemInEveryContainingCellR2

/-! The actual positive-star charts use their own barycentric straight
rays, continuously in both arguments. The same ray is available when
an overlap is read in any one containing original simplex. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Topology Function unitInterval
open scoped Topology
noncomputable section
set_option autoImplicit false

variable {X K : Type*} [TopologicalSpace X]
namespace ActualOriginalAngularFiniteSimplicialRealization
variable (R : ActualOriginalAngularFiniteSimplicialRealization K X)

theorem nativeVertexOpenStar_contains_its_actual_vertex (i : R.ActiveVertex) :
    R.actualPhysicallyNamedVertex i.val i.property∈R.actualOpenStar i.val := by
  change 0<(R.sameCarrier (R.actualPhysicallyNamedVertex i.val i.property)).val i.val
  rw [R.exact_original_vertex_weight,actualNativeWireCoordinateUnit_self]
  exact zero_lt_one

private theorem actual_native_positive_weight_stays_positive_on_the_whole_straight_segment
    {i : K} {x y : X} (hx : x∈R.actualOpenStar i) (hy : y∈R.actualOpenStar i) (t : unitInterval) :
    0<R.nativeActualBarycentricInterpolation x y t i := by
  change 0<(R.sameCarrier x).val i at hx
  change 0<(R.sameCarrier y).val i at hy
  change 0<(1-t.val)*(R.sameCarrier x).val i+t.val*(R.sameCarrier y).val i
  rcases t.property.1.eq_or_lt with at0|pos
  · rw [←at0,sub_zero,one_mul,zero_mul,add_zero]
    exact hx
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.property.2) hx.le) (mul_pos pos hy)

theorem nativePositiveStar_contractible (i : R.ActiveVertex) :
    ContractibleSpace (R.actualOpenStar i.val) := by
  let U := R.actualOpenStar i.val
  let p := R.actualPhysicallyNamedVertex i.val i.property
  have pU : p∈U := R.nativeVertexOpenStar_contains_its_actual_vertex i
  let q : U := ⟨p,pU⟩
  let read (t : unitInterval×U) := R.nativeActualBarycentricInterpolation t.2.val p t.1
  have rc : Continuous read := by
    unfold read nativeActualBarycentricInterpolation p
    fun_prop
  have room (t : unitInterval×U) : read t∈⋃s∈R.complex,actualNativeAngularCoordinateSimplex s := by
    let S := R.nativeActualSimplexAt t.2.val
    have vertexIn := R.nativePositiveLabel_is_in_every_true_simplex_carrier S.property.2 t.2.property
    have C := R.nativeVertex_is_in_each_own_recorded_barycentric_cell i vertexIn
    exact mem_iUnion.mpr ⟨S.val,mem_iUnion.mpr
      ⟨S.property.1,R.nativeActualBarycentricInterpolation_lies_in_its_same_cell S.property.2 C t.1⟩⟩
  let lift (t : unitInterval×U) : ⋃s∈R.complex,actualNativeAngularCoordinateSimplex s := ⟨read t,room t⟩
  have liftC : Continuous lift := rc.subtype_mk _
  have lives (t : unitInterval×U) : R.sameCarrier.symm (lift t)∈U := by
    change 0<(R.sameCarrier (R.sameCarrier.symm (lift t))).val i.val
    rw [R.sameCarrier.apply_symm_apply]
    exact R.actual_native_positive_weight_stays_positive_on_the_whole_straight_segment t.2.property pU t.1
  let H (t : unitInterval×U) : U := ⟨R.sameCarrier.symm (lift t),lives t⟩
  have hc : Continuous H := (R.sameCarrier.symm.continuous.comp liftC).subtype_mk _
  apply (contractible_iff_id_nullhomotopic U).2
  refine ⟨q,⟨{
    toContinuousMap:=⟨H,hc⟩
    map_zero_left:=?_
    map_one_left:=?_ }⟩⟩
  · intro x
    apply Subtype.ext
    apply R.sameCarrier.injective
    apply Subtype.ext
    change (R.sameCarrier (R.sameCarrier.symm (lift (0,x)))).val=(R.sameCarrier x.val).val
    rw [R.sameCarrier.apply_symm_apply]
    simp [lift,read,nativeActualBarycentricInterpolation]
  · intro x
    apply Subtype.ext
    apply R.sameCarrier.injective
    apply Subtype.ext
    change (R.sameCarrier (R.sameCarrier.symm (lift (1,x)))).val=(R.sameCarrier p).val
    rw [R.sameCarrier.apply_symm_apply]
    simp [lift,read,nativeActualBarycentricInterpolation]

theorem nativePositiveStar_simplyConnected (i : R.ActiveVertex) :
    IsSimplyConnected (R.actualOpenStar i.val) := by
  letI := R.nativePositiveStar_contractible i
  exact inferInstanceAs (SimplyConnectedSpace (R.actualOpenStar i.val))

def nativePositiveStarSpoke (i : R.ActiveVertex) {x : X} (hx : x∈R.actualOpenStar i.val) :
    Path (R.actualPhysicallyNamedVertex i.val i.property) x := by
  let C := R.nativeActualSimplexAt x
  let pin := R.nativePositiveLabel_is_in_every_true_simplex_carrier C.property.2 hx
  exact R.nativeRecordedSimplexStraightPath C.property.1 (R.nativeVertex_is_in_each_own_recorded_barycentric_cell i pin) C.property.2

theorem nativePositiveStarSpoke_stays_inside_its_same_actual_positive_star
    (i : R.ActiveVertex) {x : X} (hx : x∈R.actualOpenStar i.val) :
    range (R.nativePositiveStarSpoke i hx)⊆R.actualOpenStar i.val := by
  rintro _ ⟨t,rfl⟩
  change 0<(R.sameCarrier (R.nativePositiveStarSpoke i hx t)).val i.val
  unfold nativePositiveStarSpoke
  rw [R.realCoordinateOf_nativeRecordedSimplexStraightPath]
  exact R.actual_native_positive_weight_stays_positive_on_the_whole_straight_segment (R.nativeVertexOpenStar_contains_its_actual_vertex i) hx t

theorem nativePositiveStarSpoke_is_the_same_physical_segment_in_each_original_containing_cell
    (i : R.ActiveVertex) {x : X} (hx : x∈R.actualOpenStar i.val)
    {S : Set K} (hs : S∈R.complex) (xs : x∈R.nativeBarycentricCell S) :
    R.nativePositiveStarSpoke i hx=R.nativeRecordedSimplexStraightPath hs
      (R.nativeVertex_is_in_each_own_recorded_barycentric_cell i (R.nativePositiveLabel_is_in_every_true_simplex_carrier xs hx)) xs := by
  unfold nativePositiveStarSpoke
  exact R.nativeRecordedSimplexStraightPath_is_the_same_actual_path_in_any_two_containing_cells _ _ _ _ _ _

def nativeRecordedAngularEdgePath (i j : R.ActiveVertex) (e : R.actualOriginalPrimalEdge i j) :
    Path (R.actualPhysicallyNamedVertex i.val i.property) (R.actualPhysicallyNamedVertex j.val j.property) :=
  R.nativeRecordedSimplexStraightPath e (R.nativeVertex_is_in_each_own_recorded_barycentric_cell i (Or.inl rfl))
    (R.nativeVertex_is_in_each_own_recorded_barycentric_cell j (Or.inr (mem_singleton j.val)))

theorem nativeRecordedAngularEdgePath_is_the_same_physical_path_in_each_original_containing_cell
    (i j : R.ActiveVertex) (e : R.actualOriginalPrimalEdge i j)
    {S : Set K} (hs : S∈R.complex) (ii : i.val∈S) (jj : j.val∈S) :
    R.nativeRecordedAngularEdgePath i j e=R.nativeRecordedSimplexStraightPath hs
      (R.nativeVertex_is_in_each_own_recorded_barycentric_cell i ii) (R.nativeVertex_is_in_each_own_recorded_barycentric_cell j jj) := by
  unfold nativeRecordedAngularEdgePath
  exact R.nativeRecordedSimplexStraightPath_is_the_same_actual_path_in_any_two_containing_cells _ _ _ _ _ _

theorem nativePathsInTheSameBarycentricCell_are_homotopic {S : Set K} (hs : S∈R.complex)
    {x y : X} {p q : Path x y} (hp : range p⊆R.nativeBarycentricCell S) (hq : range q⊆R.nativeBarycentricCell S) :
    Path.Homotopic p q := by
  have xs : x∈R.nativeBarycentricCell S := hp ⟨0,p.source⟩
  have ys : y∈R.nativeBarycentricCell S := hp ⟨1,p.target⟩
  letI := (R.nativeBarycentricCell_simplyConnected hs xs).simplyConnectedSpace
  let a : R.nativeBarycentricCell S := ⟨x,xs⟩
  let b : R.nativeBarycentricCell S := ⟨y,ys⟩
  let lift (r : Path x y) (hr : range r⊆R.nativeBarycentricCell S) : Path a b :=
    { toFun := fun t=>⟨r t,hr (mem_range_self t)⟩
      continuous_toFun := r.continuous.subtype_mk _
      source' := Subtype.ext r.source
      target' := Subtype.ext r.target }
  have H := (SimplyConnectedSpace.paths_homotopic (lift p hp) (lift q hq)).map
    (⟨Subtype.val,continuous_subtype_val⟩ : C(R.nativeBarycentricCell S,X))
  have E : (lift p hp).map continuous_subtype_val=p := Path.ext rfl
  have F : (lift q hq).map continuous_subtype_val=q := Path.ext rfl
  change Path.Homotopic ((lift p hp).map continuous_subtype_val) ((lift q hq).map continuous_subtype_val) at H
  rwa [E,F] at H

#print axioms nativePositiveStar_simplyConnected
#print axioms nativeRecordedAngularEdgePath_is_the_same_physical_path_in_each_original_containing_cell
#print axioms nativePathsInTheSameBarycentricCell_are_homotopic
end ActualOriginalAngularFiniteSimplicialRealization
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
