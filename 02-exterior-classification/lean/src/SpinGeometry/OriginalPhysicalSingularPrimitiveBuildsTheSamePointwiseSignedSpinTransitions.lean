import C30RSeatSpin.OriginalPhysicalTrueChartEdgeBookItsExactObstructionAndVertexCorrection

/-! Exact pointwise original spin transitions from the genuine singular
primitive. The local vertex corrections solve the original chart
problem, not one on a second frame atlas. The transition matrices are
literally the rotations of the already designated physical coframes.
Smoothness is a separate local assertion, since the corrected vertex
representatives themselves need not be continuous. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Convexity Tod4 PairedGeometry RestHarmonic
open EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

theorem actual_original_quaternion_conjugation_twice (q : NativeSpinQuaternion) :
    nativeSpinQConj (nativeSpinQConj q)=q := by
  apply Prod.ext
  · rfl
  · change -(-q.2)=q.2
    exact neg_neg _

theorem actual_native_spin_product_unit_left (q : NativeSpinQuaternion) :
    nativeSpinQProduct actualSpinQOne q=q := by
  apply Prod.ext
  · simp only [nativeSpinQProduct,actualSpinQOne]
    spin_components
  · funext i
    fin_cases i <;> simp only [nativeSpinQProduct,actualSpinQOne,cross3] <;> spin_components

theorem actual_native_spin_product_unit_right (q : NativeSpinQuaternion) :
    nativeSpinQProduct q actualSpinQOne=q := by
  apply Prod.ext
  · simp only [nativeSpinQProduct,actualSpinQOne]
    spin_components
  · funext i
    fin_cases i <;> simp only [nativeSpinQProduct,actualSpinQOne,cross3] <;> spin_components

theorem actual_native_spin_product_conjugate_right (q : NativeSpinQuaternion) (h : nativeSpinQNorm q=1) :
    nativeSpinQProduct q (nativeSpinQConj q)=actualSpinQOne := by
  rw [actual_native_quaternion_prod_conj,h]
  rfl

theorem actual_native_spin_product_conjugate_left (q : NativeSpinQuaternion) (h : nativeSpinQNorm q=1) :
    nativeSpinQProduct (nativeSpinQConj q) q=actualSpinQOne := by
  have h' := actual_native_spin_product_conjugate_right (nativeSpinQConj q)
    ((actual_native_quaternion_conj_norm q).trans h)
  rw [actual_original_quaternion_conjugation_twice] at h'
  exact h'

theorem actual_native_conjugation_reverses_the_same_two_quaternion_factors (p q : NativeSpinQuaternion) :
    nativeSpinQConj (nativeSpinQProduct p q)=nativeSpinQProduct (nativeSpinQConj q) (nativeSpinQConj p) := by
  apply Prod.ext
  · simp only [nativeSpinQConj,nativeSpinQProduct]
    spin_components
  · funext i
    fin_cases i <;> simp only [nativeSpinQConj,nativeSpinQProduct,cross3] <;> spin_components

theorem actual_native_unit_quaternion_conjugation_is_the_transpose_of_its_same_rotation
    (q : NativeSpinQuaternion) (u : nativeSpinQNorm q=1) :
    nativeSpinQMatrix (nativeSpinQConj q)=(nativeSpinQMatrix q).transpose := by
  let R := nativeSpinQMatrix q
  have h : R.transpose*R=1 := by
    dsimp only [R]
    rw [actual_c30r_spin_quaternion_matrix_real_frame,u,one_pow,one_smul]
  have d : R.det=1 := by
    dsimp only [R]
    rw [actual_c30r_spin_quaternion_matrix_det,u,one_pow]
  have hr : R*R.transpose=1 := actual_physical_unit_matrix_has_both_transpose_inverse_laws R h d
  have k : nativeSpinQMatrix (nativeSpinQConj q)*R=1 := by
    rw [show R=nativeSpinQMatrix q from rfl,←actual_spin_quaternion_real_rotation_composes,
      actual_native_spin_product_conjugate_left q u,actual_native_quaternion_matrix_one]
  calc
    _=nativeSpinQMatrix (nativeSpinQConj q)*(R*R.transpose) := by rw [hr,Matrix.mul_one]
    _=(nativeSpinQMatrix (nativeSpinQConj q)*R)*R.transpose := (Matrix.mul_assoc _ _ _).symm
    _=_ := by rw [k,Matrix.one_mul]

variable {M : Type*} [TopologicalSpace M]
variable (A : ActualSpatialMetricAtlas M) (o : RestActualSpatialClosedOrientedTwo A)

def actualOriginalMeasuringChartInclusion (p : M) : C((A.chart p).source,M) :=
  ⟨Subtype.val,continuous_subtype_val⟩

def actualOriginalChartNativeFrame (p : M)
    (unit : ∀ p x,x∈(A.chart p).target → o.sign p x*o.sign p x=1)
    (sym : ∀ p x,x∈(A.chart p).target→∀ i j,A.metric p x i j=A.metric p x j i)
    (pos : ∀ p x,x∈(A.chart p).target→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p x) v)
    (diff : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q)
      ((A.chart p).target∩(A.chart p).symm ⁻¹' (A.chart q).source)) :
    ActualOriginalOrientedPhysicalFrameOver (A:=A) (o:=o) (actualOriginalMeasuringChartInclusion A p) := {
  mat := fun q x=>A.signedSpinRotation o p q (A.chart p x.val)
  continuous := by
    intro q
    apply (A.signed_spin_rotation_continuous_on_its_actual_pair_of_spatial_chart_sources o unit sym pos diff p q).comp
      continuous_subtype_val.continuousOn
    exact fun x hx=>⟨x.property,hx⟩
  orthogonal := fun q x hx=>(A.signed_spin_rotation_is_actual_unit_and_reverse_on_the_same_physical_overlap
    o unit sym pos x.property hx).1
  detOne := fun q x hx=>(A.signed_spin_rotation_is_actual_unit_and_reverse_on_the_same_physical_overlap
    o unit sym pos x.property hx).2.1
  reads := fun q r x hq hr=>(A.signed_spin_rotation_has_actual_three_chart_composition
    o unit sym pos x.property hq hr).symm }

variable {A o}

structure ActualOriginalChartCorrectedVertexData
    (P : ActualOriginalPhysicalSingularSpinChoices A o)
    (a : NativeChain M 1→ₗ[ZMod 2]ZMod 2) where
  F : ∀p,ActualOriginalOrientedPhysicalFrameOver (A:=A) (o:=o) (actualOriginalMeasuringChartInclusion A p)
  Fread : ∀p q x,(F p).mat q x=A.signedSpinRotation o p q (A.chart p x.val)
  U : ∀p,ActualOriginalFramedSpaceEdgeBook P (F p)
  d : ∀p,(A.chart p).source→ZMod 2
  corrected : ∀p (e : C(NativeSimplex 1,(A.chart p).source)),
    a (nativeGenerator ((actualOriginalMeasuringChartInclusion A p).comp e))+
      (U p).endpointCharge e 0+(U p).endpointCharge e 1=
      d p (e (originalSingularPhysicalVertex 1 1))+d p (e (originalSingularPhysicalVertex 1 0))

theorem actual_one_true_singular_spin_primitive_corrects_the_vertices_of_every_original_simply_connected_measuring_chart
    (P : ActualOriginalPhysicalSingularSpinChoices A o)
    (a : NativeChain M 1→ₗ[ZMod 2]ZMod 2)
    (paid : a.comp (nativeDel2 M)=P.originalSingularSpinObstruction)
    (connected : ∀p,SimplyConnectedSpace (A.chart p).source)
    (unit : ∀ p x,x∈(A.chart p).target → o.sign p x*o.sign p x=1)
    (sym : ∀ p x,x∈(A.chart p).target→∀ i j,A.metric p x i j=A.metric p x j i)
    (pos : ∀ p x,x∈(A.chart p).target→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p x) v)
    (diff : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q)
      ((A.chart p).target∩(A.chart p).symm ⁻¹' (A.chart q).source)) :
    Nonempty (ActualOriginalChartCorrectedVertexData P a) := by
  let F := fun p=>actualOriginalChartNativeFrame A o p unit sym pos diff
  let U := fun p=>Classical.choice (one_true_physical_frame_on_an_original_subspace_has_one_genuine_vertex_and_edge_quaternion_book
    P (F p) unit sym pos)
  have h (p : M) : ∃ d : (A.chart p).source→ZMod 2,∀e : C(NativeSimplex 1,(A.chart p).source),
      a (nativeGenerator ((actualOriginalMeasuringChartInclusion A p).comp e))+
        (U p).endpointCharge e 0+(U p).endpointCharge e 1=
        d (e (originalSingularPhysicalVertex 1 1))+d (e (originalSingularPhysicalVertex 1 0)) := by
    letI : SimplyConnectedSpace (A.chart p).source := connected p
    exact (U p).on_the_same_simply_connected_actual_subspace_the_exact_global_and_local_spin_edge_books_differ_by_one_true_vertex_correction
      a paid unit sym pos
  choose d hd using h
  exact ⟨⟨F,fun _ _ _=>rfl,U,d,hd⟩⟩

namespace ActualOriginalChartCorrectedVertexData

variable {P : ActualOriginalPhysicalSingularSpinChoices A o}
variable {a : NativeChain M 1→ₗ[ZMod 2]ZMod 2}
variable (C : ActualOriginalChartCorrectedVertexData P a)

def nativeCorrectedVertex (p x : M) : NativeSpinQuaternion := by
  classical
  exact if h : x∈(A.chart p).source then actualSpinLiftSign (C.d p ⟨x,h⟩) ((C.U p).V ⟨x,h⟩)
    else actualSpinQOne

theorem nativeCorrectedVertex_reads (p x : M) (h : x∈(A.chart p).source) :
    nativeSpinQNorm (nativeCorrectedVertex C p x)=1 ∧
      nativeSpinQMatrix (nativeCorrectedVertex C p x)=A.signedSpinRotation o p x (A.chart p x) := by
  unfold nativeCorrectedVertex
  rw [dif_pos h]
  obtain ⟨N,Q⟩ := actual_spin_lift_sign_preserves_physical_matrix (C.d p ⟨x,h⟩) ((C.U p).V ⟨x,h⟩)
  refine ⟨N.trans ((C.U p).vnorm ⟨x,h⟩),?_⟩
  exact Q.trans (((C.U p).vmat ⟨x,h⟩).trans (C.Fread p x ⟨x,h⟩))

def originalSignedPointwiseLift (p q x : M) : NativeSpinQuaternion :=
  nativeSpinQProduct (nativeSpinQConj (nativeCorrectedVertex C q x)) (nativeCorrectedVertex C p x)

theorem originalSignedPointwiseLift_physical (p q x : M)
    (hp : x∈(A.chart p).source) (hq : x∈(A.chart q).source)
    (unit : ∀ p x,x∈(A.chart p).target → o.sign p x*o.sign p x=1)
    (sym : ∀ p x,x∈(A.chart p).target→∀ i j,A.metric p x i j=A.metric p x j i)
    (pos : ∀ p x,x∈(A.chart p).target→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p x) v) :
    nativeSpinQNorm (originalSignedPointwiseLift C p q x)=1 ∧
      nativeSpinQMatrix (originalSignedPointwiseLift C p q x)=A.signedSpinRotation o p q (A.chart p x) := by
  obtain ⟨Vp,VRp⟩:=nativeCorrectedVertex_reads C p x hp
  obtain ⟨Vq,VRq⟩:=nativeCorrectedVertex_reads C q x hq
  constructor
  · rw [originalSignedPointwiseLift,actual_spin_quaternion_norm_product,actual_native_quaternion_conj_norm,Vp,Vq,mul_one]
  · rw [originalSignedPointwiseLift,actual_spin_quaternion_real_rotation_composes,
      actual_native_unit_quaternion_conjugation_is_the_transpose_of_its_same_rotation _ Vq,VRp,VRq,
      (A.signed_spin_rotation_is_actual_unit_and_reverse_on_the_same_physical_overlap o unit sym pos hq (A.memSource x)).2.2]
    exact A.signed_spin_rotation_has_actual_three_chart_composition o unit sym pos hp (A.memSource x) hq

theorem originalSignedPointwiseLift_identity (p x : M) (hp : x∈(A.chart p).source) :
    originalSignedPointwiseLift C p p x=actualSpinQOne :=
  actual_native_spin_product_conjugate_left _ (nativeCorrectedVertex_reads C p x hp).1

theorem originalSignedPointwiseLift_reverse (p q x : M) :
    originalSignedPointwiseLift C q p x=nativeSpinQConj (originalSignedPointwiseLift C p q x) := by
  rw [originalSignedPointwiseLift,originalSignedPointwiseLift,
    actual_native_conjugation_reverses_the_same_two_quaternion_factors,actual_original_quaternion_conjugation_twice]

theorem originalSignedPointwiseLift_cocycle (p q r x : M) (hq : x∈(A.chart q).source) :
    nativeSpinQProduct (originalSignedPointwiseLift C q r x) (originalSignedPointwiseLift C p q x)=
      originalSignedPointwiseLift C p r x := by
  unfold originalSignedPointwiseLift
  rw [actual_spin_quaternion_product_assoc _ (nativeCorrectedVertex C q x),
    ←actual_spin_quaternion_product_assoc (nativeCorrectedVertex C q x) (nativeSpinQConj (nativeCorrectedVertex C q x)),
    actual_native_spin_product_conjugate_right _ (nativeCorrectedVertex_reads C q x hq).1,
    actual_native_spin_product_unit_left]

end ActualOriginalChartCorrectedVertexData

#print axioms actual_one_true_singular_spin_primitive_corrects_the_vertices_of_every_original_simply_connected_measuring_chart
#print axioms ActualOriginalChartCorrectedVertexData.originalSignedPointwiseLift_physical
#print axioms ActualOriginalChartCorrectedVertexData.originalSignedPointwiseLift_cocycle
end
end EMClassification.Tod3.SpinClifford
