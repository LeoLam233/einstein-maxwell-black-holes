import C30RSeatSpin.OriginalPhysicalSingularSimplexCarriesItsOwnFrameAndItsActualGaugeChange
import C30RSeatSpin.OriginalPhysicalQuaternionEdgeChargeHasOnlyItsTwoTrueEndpointSigns

/-! The original physical frame bundle on genuine singular triangles.
The three reference edges are the actual singular faces, so an edge shared
by two triangles is the same continuous map and uses the same one chosen
edge frame and the same two endpoint quaternions. For a fixed triangular
frame the three continuous quaternion comparisons lift its true overlap
with these edge frames. Their endpoint products really lie over the
same old rotation, in the one native orientation at that endpoint. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Convexity Tod4 PairedGeometry RestHarmonic
open EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

variable {M : Type*} [TopologicalSpace M]
variable {A : ActualSpatialMetricAtlas M} {o : RestActualSpatialClosedOrientedTwo A}
variable {n m : ℕ}

def ActualNativeSingularSimplexPhysicalFrame.pull
    {f : C(NativeSimplex n,M)} (F : ActualNativeSingularSimplexPhysicalFrame A o f)
    (e : C(NativeSimplex m,NativeSimplex n)) :
    ActualNativeSingularSimplexPhysicalFrame A o (f.comp e) where
  mat := fun p x=>F.mat p (e x)
  continuous := fun p=>(F.continuous p).comp e.continuous.continuousOn (fun _ h=>h)
  orthogonal := fun p x h=>F.orthogonal p (e x) h
  positive_det := fun p x h=>F.positive_det p (e x) h
  same_frame := fun p q x hp hq=>F.same_frame p q (e x) hp hq

def originalSingularPhysicalVertex (n : ℕ) (i : Fin (n+1)) : NativeSimplex n :=
  StdSimplex.single i

@[simp] theorem original_native_triangle_face_preserves_its_two_numbered_physical_vertices
    (i : Fin 3) (j : Fin 2) :
    singularTriangleFace i (originalSingularPhysicalVertex 1 j)=
      originalSingularPhysicalVertex 2 (i.succAbove j) := StdSimplex.map_single _ _

structure ActualOriginalPhysicalSingularVertexLifts
    {f : C(NativeSimplex n,M)} (F : ActualNativeSingularSimplexPhysicalFrame A o f) where
  q : Fin (n+1)→NativeSpinQuaternion
  norm : ∀i,nativeSpinQNorm (q i)=1
  matrix : ∀i,nativeSpinQMatrix (q i)=
    F.mat (f (originalSingularPhysicalVertex n i)) (originalSingularPhysicalVertex n i)

theorem actual_physical_frames_have_true_unit_quaternion_values_at_all_their_original_vertices
    {f : C(NativeSimplex n,M)} (F : ActualNativeSingularSimplexPhysicalFrame A o f) :
    Nonempty (ActualOriginalPhysicalSingularVertexLifts F) := by
  have h (i : Fin (n+1)) :
      ∃ q,nativeSpinQNorm q=1 ∧ nativeSpinQMatrix q=
        F.mat (f (originalSingularPhysicalVertex n i)) (originalSingularPhysicalVertex n i) := by
    let v := originalSingularPhysicalVertex n i
    exact one_actual_oriented_physical_rotation_has_a_unit_quaternion _
      (F.orthogonal (f v) v (A.memSource _)) (F.positive_det (f v) v (A.memSource _))
  choose q hq using h
  exact ⟨⟨q,fun i=>(hq i).1,fun i=>(hq i).2⟩⟩

structure ActualOriginalPhysicalSingularEdgeFrame
    (A : ActualSpatialMetricAtlas M) (o : RestActualSpatialClosedOrientedTwo A)
    (e : C(NativeSimplex 1,M)) where
  F : ActualNativeSingularSimplexPhysicalFrame A o e
  V : ActualOriginalPhysicalSingularVertexLifts F

theorem actual_each_true_singular_edge_has_its_physical_frame_and_original_endpoint_lifts
    (e : C(NativeSimplex 1,M))
    (unit : ∀ p x,x∈(A.chart p).target → o.sign p x*o.sign p x=1)
    (sym : ∀ p x,x∈(A.chart p).target→∀ i j,A.metric p x i j=A.metric p x j i)
    (pos : ∀ p x,x∈(A.chart p).target→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p x) v)
    (diff : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q)
      ((A.chart p).target∩(A.chart p).symm ⁻¹' (A.chart q).source)) :
    Nonempty (ActualOriginalPhysicalSingularEdgeFrame A o e) := by
  obtain ⟨F⟩ := one_genuine_singular_simplex_has_a_physical_oriented_frame_of_the_original_atlas_on_its_entire_image
    A o e unit sym pos diff
  obtain ⟨V⟩ := actual_physical_frames_have_true_unit_quaternion_values_at_all_their_original_vertices F
  exact ⟨⟨F,V⟩⟩

theorem actual_any_genuine_singular_comparison_rotation_has_a_continuous_unit_quaternion_lift
    (R : C(NativeSimplex n,SpinRealMatrix))
    (inSO : ∀x,(R x).transpose*R x=1 ∧ (R x).det=1) :
    ∃ L : C(NativeSimplex n,NativeSpinQuaternion),
      ∀x,nativeSpinQNorm (L x)=1 ∧ nativeSpinQMatrix (L x)=R x := by
  let x₀ := originalSingularPhysicalVertex n 0
  obtain ⟨q,hq,Q⟩ := one_actual_oriented_physical_rotation_has_a_unit_quaternion _
    (inSO x₀).1 (inSO x₀).2
  obtain ⟨L,hL,_⟩ := actual_rotation_of_a_genuine_singular_simplex_lifts_uniquely_with_its_original_value
    n R inSO x₀ q hq Q
  exact ⟨L,hL.1⟩

structure ActualOriginalPhysicalSingularTriangleGauge
    (s : C(NativeSimplex 2,M))
    (E : ∀e : C(NativeSimplex 1,M),ActualOriginalPhysicalSingularEdgeFrame A o e) where
  F : ActualNativeSingularSimplexPhysicalFrame A o s
  V : ActualOriginalPhysicalSingularVertexLifts F
  L : Fin 3→C(NativeSimplex 1,NativeSpinQuaternion)
  norm : ∀i x,nativeSpinQNorm (L i x)=1
  matrix : ∀ i x p,s (singularTriangleFace i x)∈(A.chart p).source→
    nativeSpinQMatrix (L i x)=(F.mat p (singularTriangleFace i x)).transpose*
      (E (s.comp (singularTriangleFace i))).F.mat p x

theorem actual_any_original_singular_triangle_frame_with_vertex_lifts_has_comparisons_to_its_same_three_true_edges
    {s : C(NativeSimplex 2,M)}
    (E : ∀e : C(NativeSimplex 1,M),ActualOriginalPhysicalSingularEdgeFrame A o e)
    (F : ActualNativeSingularSimplexPhysicalFrame A o s)
    (V : ActualOriginalPhysicalSingularVertexLifts F)
    (unit : ∀ p x,x∈(A.chart p).target → o.sign p x*o.sign p x=1)
    (sym : ∀ p x,x∈(A.chart p).target→∀ i j,A.metric p x i j=A.metric p x j i)
    (pos : ∀ p x,x∈(A.chart p).target→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p x) v) :
    ∃ G : ActualOriginalPhysicalSingularTriangleGauge s E,G.F=F ∧ HEq G.V V := by
  have L (i : Fin 3) :
      ∃ U : C(NativeSimplex 1,NativeSpinQuaternion),
        (∀x,nativeSpinQNorm (U x)=1) ∧
        ∀ x p,s (singularTriangleFace i x)∈(A.chart p).source→
           nativeSpinQMatrix (U x)=(F.mat p (singularTriangleFace i x)).transpose*
            (E (s.comp (singularTriangleFace i))).F.mat p x := by
    obtain ⟨R,hR,_⟩ := every_two_original_physical_frames_of_one_genuine_singular_simplex_have_one_continuous_native_comparison_rotation
      A o (F.pull (singularTriangleFace i)) (E (s.comp (singularTriangleFace i))).F unit sym pos
    obtain ⟨U,hU⟩ := actual_any_genuine_singular_comparison_rotation_has_a_continuous_unit_quaternion_lift R hR.1
    exact ⟨U,fun x=>(hU x).1,fun x p hp=>(hU x).2.trans (hR.2 p x hp)⟩
  choose Q hQ using L
  exact ⟨⟨F,V,Q,fun i=>(hQ i).1,fun i=>(hQ i).2⟩,rfl,HEq.rfl⟩

theorem actual_each_original_singular_triangle_has_one_physical_gauge_over_its_same_three_true_edges
    {s : C(NativeSimplex 2,M)}
    (E : ∀e : C(NativeSimplex 1,M),ActualOriginalPhysicalSingularEdgeFrame A o e)
    (unit : ∀ p x,x∈(A.chart p).target → o.sign p x*o.sign p x=1)
    (sym : ∀ p x,x∈(A.chart p).target→∀ i j,A.metric p x i j=A.metric p x j i)
    (pos : ∀ p x,x∈(A.chart p).target→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p x) v)
    (diff : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q)
      ((A.chart p).target∩(A.chart p).symm ⁻¹' (A.chart q).source)) :
    Nonempty (ActualOriginalPhysicalSingularTriangleGauge s E) := by
  obtain ⟨F⟩ := one_genuine_singular_simplex_has_a_physical_oriented_frame_of_the_original_atlas_on_its_entire_image
    A o s unit sym pos diff
  obtain ⟨V⟩ := actual_physical_frames_have_true_unit_quaternion_values_at_all_their_original_vertices F
  obtain ⟨G,_,_⟩ := actual_any_original_singular_triangle_frame_with_vertex_lifts_has_comparisons_to_its_same_three_true_edges
    E F V unit sym pos
  exact ⟨G⟩

theorem actual_physical_unit_matrix_has_both_transpose_inverse_laws
    (B : SpinRealMatrix) (oB : B.transpose*B=1) (dB : B.det=1) : B*B.transpose=1 := by
  have u : IsUnit B.det := by rw [dB]; exact isUnit_one
  rw [←Matrix.inv_eq_left_inv oB,Matrix.mul_nonsing_inv _ u]

namespace ActualOriginalPhysicalSingularTriangleGauge

variable {s : C(NativeSimplex 2,M)}
variable {E : ∀e : C(NativeSimplex 1,M),ActualOriginalPhysicalSingularEdgeFrame A o e}

def originalEndpointProduct (G : ActualOriginalPhysicalSingularTriangleGauge s E)
    (i : Fin 3) (j : Fin 2) : NativeSpinQuaternion :=
  nativeSpinQProduct (G.V.q (i.succAbove j)) (G.L i (originalSingularPhysicalVertex 1 j))

theorem original_endpoint_product_is_the_same_actual_unit_rotation
    (G : ActualOriginalPhysicalSingularTriangleGauge s E) (i : Fin 3) (j : Fin 2) :
    nativeSpinQNorm (G.originalEndpointProduct i j)=1 ∧
      nativeSpinQMatrix (G.originalEndpointProduct i j)=
         nativeSpinQMatrix ((E (s.comp (singularTriangleFace i))).V.q j) := by
  let x := originalSingularPhysicalVertex 1 j
  let y := originalSingularPhysicalVertex 2 (i.succAbove j)
  let p := s (singularTriangleFace i x)
  have same : singularTriangleFace i x=y :=
    original_native_triangle_face_preserves_its_two_numbered_physical_vertices i j
  have st : s y=p := congrArg s same.symm
  have hp : s (singularTriangleFace i x)∈(A.chart p).source := A.memSource p
  have hy : s y∈(A.chart p).source := st.symm ▸ A.memSource p
  have Inv := actual_physical_unit_matrix_has_both_transpose_inverse_laws _
    (G.F.orthogonal p y hy) (G.F.positive_det p y hy)
  constructor
  · rw [originalEndpointProduct,actual_spin_quaternion_norm_product,G.V.norm,G.norm,mul_one]
  · rw [originalEndpointProduct,actual_spin_quaternion_real_rotation_composes]
    rw [G.V.matrix,G.matrix i x p hp,(E (s.comp (singularTriangleFace i))).V.matrix]
    change G.F.mat (s y) y*((G.F.mat p (singularTriangleFace i x)).transpose*
      (E (s.comp (singularTriangleFace i))).F.mat p x)=
        (E (s.comp (singularTriangleFace i))).F.mat p x
    rw [st,same,←Matrix.mul_assoc,Inv,Matrix.one_mul]

def originalEndpointCharge (G : ActualOriginalPhysicalSingularTriangleGauge s E)
    (i : Fin 3) (j : Fin 2) : ZMod 2 :=
  actualNativeRelativeSpinSign (G.originalEndpointProduct i j) ((E (s.comp (singularTriangleFace i))).V.q j)

def originalTriangleCharge (G : ActualOriginalPhysicalSingularTriangleGauge s E) : ZMod 2 :=
  ∑ i : Fin 3,(G.originalEndpointCharge i 0+G.originalEndpointCharge i 1)

end ActualOriginalPhysicalSingularTriangleGauge

#print axioms actual_each_true_singular_edge_has_its_physical_frame_and_original_endpoint_lifts
#print axioms actual_each_original_singular_triangle_has_one_physical_gauge_over_its_same_three_true_edges
#print axioms ActualOriginalPhysicalSingularTriangleGauge.original_endpoint_product_is_the_same_actual_unit_rotation
end
end EMClassification.Tod3.SpinClifford
