import C30RSeatSpin.OriginalPhysicalTheConnectedOriginalAngularTriangulationHasItsOwnConnectedPrimalGraphAndExactUnorientedEdgeSignsR2
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! The finite coordinates are used only to construct paths on the real
angular carrier: each coordinate simplex is identified with its exact
physical preimage, and the true straight path between two points is
identical in every actual containing simplex. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Topology unitInterval
open scoped Topology
noncomputable section
set_option autoImplicit false

variable {X K : Type*} [TopologicalSpace X]
namespace ActualOriginalAngularFiniteSimplicialRealization
variable (R : ActualOriginalAngularFiniteSimplicialRealization K X)

def nativeBarycentricCell (s : Set K) : Set X :=
  (fun x=>(R.sameCarrier x).val) ⁻¹' actualNativeAngularCoordinateSimplex s

def nativeBarycentricCellHomeo {s : Set K} (hs : s∈R.complex) :
    nativeBarycentricCell R s ≃ₜ actualNativeAngularCoordinateSimplex s := by
  let F (x : nativeBarycentricCell R s) : actualNativeAngularCoordinateSimplex s :=
    ⟨(R.sameCarrier x.val).val,x.property⟩
  let G (y : actualNativeAngularCoordinateSimplex s) : ⋃ D∈R.complex,actualNativeAngularCoordinateSimplex D :=
    ⟨y.val,mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨hs,y.property⟩⟩⟩
  have ec : Continuous G := continuous_subtype_val.subtype_mk _
  have out (y : actualNativeAngularCoordinateSimplex s) :
      R.sameCarrier.symm (G y)∈nativeBarycentricCell R s := by
    change (R.sameCarrier (R.sameCarrier.symm (G y))).val∈actualNativeAngularCoordinateSimplex s
    rw [R.sameCarrier.apply_symm_apply]
    exact y.property
  refine {
    toFun := F
    invFun := fun y=>⟨R.sameCarrier.symm (G y),out y⟩
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := (continuous_subtype_val.comp (R.sameCarrier.continuous.comp continuous_subtype_val)).subtype_mk _
    continuous_invFun := (R.sameCarrier.symm.continuous.comp ec).subtype_mk _ }
  · intro x
    apply Subtype.ext
    change R.sameCarrier.symm (G (F x))=x.val
    have eq : G (F x)=R.sameCarrier x.val := Subtype.ext rfl
    rw [eq,R.sameCarrier.symm_apply_apply]
  · intro y
    apply Subtype.ext
    change (R.sameCarrier (R.sameCarrier.symm (G y))).val=y.val
    rw [R.sameCarrier.apply_symm_apply]

theorem nativeBarycentricCell_simplyConnected {s : Set K} (hs : s∈R.complex)
    {x : X} (hx : x∈R.nativeBarycentricCell s) : IsSimplyConnected (R.nativeBarycentricCell s) := by
  letI : ContractibleSpace (actualNativeAngularCoordinateSimplex s) :=
    (convex_convexHull ℝ (actualNativeWireCoordinateUnit '' s)).contractibleSpace ⟨(R.sameCarrier x).val,hx⟩
  letI : ContractibleSpace (R.nativeBarycentricCell s) := (R.nativeBarycentricCellHomeo hs).contractibleSpace
  exact inferInstanceAs (SimplyConnectedSpace (R.nativeBarycentricCell s))

def nativeActualSimplexAt (x : X) :
    {s : Set K // s∈R.complex ∧ x∈R.nativeBarycentricCell s} := by
  classical
  apply Classical.choice
  obtain ⟨s,hs⟩ := mem_iUnion.mp (R.sameCarrier x).property
  obtain ⟨yes,hit⟩ := mem_iUnion.mp hs
  exact ⟨⟨s,yes,hit⟩⟩

theorem nativePositiveLabel_is_in_every_true_simplex_carrier
    {x : X} {s : Set K} {i : K} (hx : x∈R.nativeBarycentricCell s)
    (positive : x∈R.actualOpenStar i) : i∈s := by
  letI : Finite K := R.labelsFinite
  letI : Fintype K := Fintype.ofFinite K
  have data := (Set.ext_iff.mp
    (the_standard_same_label_angular_simplex_has_exactly_its_nonnegative_unit_weights_and_its_written_support s)
      (R.sameCarrier x).val).1 hx
  change 0<(R.sameCarrier x).val i at positive
  by_contra no
  exact (ne_of_gt positive) (data.2.2 i no)

theorem nativeVertex_is_in_each_own_recorded_barycentric_cell
    {s : Set K} (i : R.ActiveVertex) (read : i.val∈s) :
    R.actualPhysicallyNamedVertex i.val i.property∈R.nativeBarycentricCell s := by
  change (R.sameCarrier (R.actualPhysicallyNamedVertex i.val i.property)).val∈actualNativeAngularCoordinateSimplex s
  rw [R.exact_original_vertex_weight i.val i.property]
  exact subset_convexHull ℝ _ ⟨i.val,read,rfl⟩

def nativeActualBarycentricInterpolation (x y : X) (t : unitInterval) : K→ℝ :=
  (1-t.val) • (R.sameCarrier x).val+t.val • (R.sameCarrier y).val

theorem nativeActualBarycentricInterpolation_continuous (x y : X) :
    Continuous (R.nativeActualBarycentricInterpolation x y) := by
  unfold nativeActualBarycentricInterpolation
  fun_prop

theorem nativeActualBarycentricInterpolation_lies_in_its_same_cell {s : Set K} {x y : X}
    (hx : x∈R.nativeBarycentricCell s) (hy : y∈R.nativeBarycentricCell s) (t : unitInterval) :
    R.nativeActualBarycentricInterpolation x y t∈actualNativeAngularCoordinateSimplex s :=
  (convex_convexHull ℝ _) hx hy (sub_nonneg.mpr t.property.2) t.property.1 (by ring)

def nativeRecordedSimplexStraightPath {s : Set K} (hs : s∈R.complex) {x y : X}
    (hx : x∈R.nativeBarycentricCell s) (hy : y∈R.nativeBarycentricCell s) : Path x y := by
  let F (t : unitInterval) : ⋃ τ∈R.complex,actualNativeAngularCoordinateSimplex τ :=
    ⟨R.nativeActualBarycentricInterpolation x y t,mem_iUnion.mpr
      ⟨s,mem_iUnion.mpr ⟨hs,R.nativeActualBarycentricInterpolation_lies_in_its_same_cell hx hy t⟩⟩⟩
  have Fc : Continuous F := (R.nativeActualBarycentricInterpolation_continuous x y).subtype_mk _
  refine { toContinuousMap := ⟨R.sameCarrier.symm ∘ F,R.sameCarrier.symm.continuous.comp Fc⟩
           source' := ?_
           target' := ?_ }
  · change R.sameCarrier.symm (F 0)=x
    have at0 : F 0=R.sameCarrier x := Subtype.ext (by simp [F,nativeActualBarycentricInterpolation])
    rw [at0,R.sameCarrier.symm_apply_apply]
  · change R.sameCarrier.symm (F 1)=y
    have at1 : F 1=R.sameCarrier y := Subtype.ext (by simp [F,nativeActualBarycentricInterpolation])
    rw [at1,R.sameCarrier.symm_apply_apply]

theorem realCoordinateOf_nativeRecordedSimplexStraightPath {s : Set K} (hs : s∈R.complex) {x y : X}
    (hx : x∈R.nativeBarycentricCell s) (hy : y∈R.nativeBarycentricCell s) (t : unitInterval) :
    (R.sameCarrier (R.nativeRecordedSimplexStraightPath hs hx hy t)).val=
      R.nativeActualBarycentricInterpolation x y t := by
  unfold nativeRecordedSimplexStraightPath
  change (R.sameCarrier (R.sameCarrier.symm _)).val=_
  rw [R.sameCarrier.apply_symm_apply]

theorem nativeRecordedSimplexStraightPath_has_range_inside_the_same_physical_cell {s : Set K}
    (hs : s∈R.complex) {x y : X} (hx : x∈R.nativeBarycentricCell s) (hy : y∈R.nativeBarycentricCell s) :
    range (R.nativeRecordedSimplexStraightPath hs hx hy)⊆R.nativeBarycentricCell s := by
  rintro _ ⟨t,rfl⟩
  change (R.sameCarrier (R.nativeRecordedSimplexStraightPath hs hx hy t)).val∈actualNativeAngularCoordinateSimplex s
  rw [R.realCoordinateOf_nativeRecordedSimplexStraightPath]
  exact R.nativeActualBarycentricInterpolation_lies_in_its_same_cell hx hy t

theorem nativeRecordedSimplexStraightPath_is_the_same_actual_path_in_any_two_containing_cells
    {s t : Set K} (hs : s∈R.complex) (ht : t∈R.complex) {x y : X}
    (xs : x∈R.nativeBarycentricCell s) (ys : y∈R.nativeBarycentricCell s)
    (xt : x∈R.nativeBarycentricCell t) (yt : y∈R.nativeBarycentricCell t) :
    R.nativeRecordedSimplexStraightPath hs xs ys=R.nativeRecordedSimplexStraightPath ht xt yt := by
  apply Path.ext
  funext u
  apply R.sameCarrier.injective
  apply Subtype.ext
  rw [R.realCoordinateOf_nativeRecordedSimplexStraightPath,R.realCoordinateOf_nativeRecordedSimplexStraightPath]

#print axioms nativeBarycentricCell_simplyConnected
#print axioms nativeRecordedSimplexStraightPath_has_range_inside_the_same_physical_cell
#print axioms nativeRecordedSimplexStraightPath_is_the_same_actual_path_in_any_two_containing_cells
end ActualOriginalAngularFiniteSimplicialRealization
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
