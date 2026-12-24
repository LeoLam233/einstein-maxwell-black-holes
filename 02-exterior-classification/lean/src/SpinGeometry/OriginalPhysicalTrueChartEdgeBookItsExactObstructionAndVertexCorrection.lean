import C30RSeatSpin.OriginalPhysicalSingularCochainRespectsTheOriginalCollarDeformation

/-! The local primitive of the actual singular spin obstruction with
its *own* physical vertex and edge quaternions retained. Over any
simply connected actual original spatial chart, a genuine global
singular primitive differs from that exact local edge cochain by the
vertex coboundary of that very chart. No connectedness of an entire
pairwise overlap is imposed. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Convexity Tod4 PairedGeometry RestHarmonic
open EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]
variable {A : ActualSpatialMetricAtlas M} {o : RestActualSpatialClosedOrientedTwo A}

structure ActualOriginalOrientedPhysicalFrameOver (f : C(X,M)) where
  mat : M→X→SpinRealMatrix
  continuous : ∀p,ContinuousOn (mat p) (f ⁻¹' (A.chart p).source)
  orthogonal : ∀p x,f x∈(A.chart p).source→(mat p x).transpose*mat p x=1
  detOne : ∀p x,f x∈(A.chart p).source→(mat p x).det=1
  reads : ∀p q x,f x∈(A.chart p).source→f x∈(A.chart q).source→
    mat q x=A.signedSpinRotation o p q (A.chart p (f x))*mat p x

def ActualOriginalOrientedPhysicalFrameOver.readOnSimplex
    {f : C(X,M)} (B : ActualOriginalOrientedPhysicalFrameOver (A:=A) (o:=o) f)
    {n : ℕ} (s : C(NativeSimplex n,X)) :
    ActualNativeSingularSimplexPhysicalFrame A o (f.comp s) where
  mat := fun p x=>B.mat p (s x)
  continuous := fun p=>(B.continuous p).comp s.continuous.continuousOn fun _ hx=>hx
  orthogonal := fun p x hx=>B.orthogonal p (s x) hx
  positive_det := fun p x hx=>B.detOne p (s x) hx
  same_frame := fun p q x hp hq=>B.reads p q (s x) hp hq

structure ActualOriginalFramedSpaceEdgeBook
    (P : ActualOriginalPhysicalSingularSpinChoices A o)
    {f : C(X,M)} (B : ActualOriginalOrientedPhysicalFrameOver (A:=A) (o:=o) f) where
  V : X→NativeSpinQuaternion
  vnorm : ∀ x,nativeSpinQNorm (V x)=1
  vmat : ∀ x,nativeSpinQMatrix (V x)=B.mat (f x) x
  E : C(NativeSimplex 1,X)→C(NativeSimplex 1,NativeSpinQuaternion)
  enorm : ∀e x,nativeSpinQNorm (E e x)=1
  emat : ∀ e x p,f (e x)∈(A.chart p).source→
    nativeSpinQMatrix (E e x)=(B.mat p (e x)).transpose*(P.E (f.comp e)).F.mat p x

theorem one_true_physical_frame_on_an_original_subspace_has_one_genuine_vertex_and_edge_quaternion_book
    (P : ActualOriginalPhysicalSingularSpinChoices A o)
    {f : C(X,M)} (B : ActualOriginalOrientedPhysicalFrameOver (A:=A) (o:=o) f)
    (unit : ∀ p x,x∈(A.chart p).target → o.sign p x*o.sign p x=1)
    (sym : ∀ p x,x∈(A.chart p).target→∀ i j,A.metric p x i j=A.metric p x j i)
    (pos : ∀ p x,x∈(A.chart p).target→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p x) v) :
    Nonempty (ActualOriginalFramedSpaceEdgeBook P B) := by
  have v (x : X) := one_actual_oriented_physical_rotation_has_a_unit_quaternion _
    (B.orthogonal (f x) x (A.memSource _)) (B.detOne (f x) x (A.memSource _))
  choose V h using v
  have Q (e : C(NativeSimplex 1,X)) :
      ∃ U : C(NativeSimplex 1,NativeSpinQuaternion),
        (∀x,nativeSpinQNorm (U x)=1) ∧
        ∀x p,f (e x)∈(A.chart p).source→nativeSpinQMatrix (U x)=
          (B.mat p (e x)).transpose*(P.E (f.comp e)).F.mat p x := by
    obtain ⟨R,hR,_⟩ := every_two_original_physical_frames_of_one_genuine_singular_simplex_have_one_continuous_native_comparison_rotation
      A o (B.readOnSimplex e) (P.E (f.comp e)).F unit sym pos
    obtain ⟨L,hL⟩ := actual_any_genuine_singular_comparison_rotation_has_a_continuous_unit_quaternion_lift R hR.1
    exact ⟨L,fun x=>(hL x).1,fun x p hp=>(hL x).2.trans (hR.2 p x hp)⟩
  choose E hm using Q
  exact ⟨⟨V,fun x=>(h x).1,fun x=>(h x).2,E,fun e=>(hm e).1,fun e=>(hm e).2⟩⟩

namespace ActualOriginalFramedSpaceEdgeBook
variable {P : ActualOriginalPhysicalSingularSpinChoices A o}
variable {f : C(X,M)} {B : ActualOriginalOrientedPhysicalFrameOver (A:=A) (o:=o) f}

def endpointCharge (U : ActualOriginalFramedSpaceEdgeBook P B) (e : C(NativeSimplex 1,X)) (j : Fin 2) : ZMod 2 :=
  let x := originalSingularPhysicalVertex 1 j
  actualNativeRelativeSpinSign (nativeSpinQProduct (U.V (e x)) (U.E e x)) ((P.E (f.comp e)).V.q j)

def edgeLinearCharge (U : ActualOriginalFramedSpaceEdgeBook P B) : NativeChain X 1 →ₗ[ZMod 2] ZMod 2 :=
  Finsupp.lsum (ZMod 2) (fun e=>LinearMap.toSpanSingleton (ZMod 2) _ (U.endpointCharge e 0+U.endpointCharge e 1))

@[simp] theorem edgeLinearCharge_reads_true_genuine_edge
    (U : ActualOriginalFramedSpaceEdgeBook P B) (e : C(NativeSimplex 1,X)) :
    U.edgeLinearCharge (nativeGenerator e)=U.endpointCharge e 0+U.endpointCharge e 1 := by
  rw [edgeLinearCharge,nativeGenerator,Finsupp.lsum_single,LinearMap.toSpanSingleton_apply_one]

theorem this_same_original_vertex_and_edge_book_pays_the_restriction_of_the_identical_singular_obstruction
    (U : ActualOriginalFramedSpaceEdgeBook P B)
    (unit : ∀ p x,x∈(A.chart p).target → o.sign p x*o.sign p x=1)
    (sym : ∀ p x,x∈(A.chart p).target→∀ i j,A.metric p x i j=A.metric p x j i)
    (pos : ∀ p x,x∈(A.chart p).target→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p x) v) :
    U.edgeLinearCharge.comp (nativeDel2 X)=P.originalSingularSpinObstruction.comp (nativeChainPush f 2) := by
  have chargeAt (s : C(NativeSimplex 2,X)) :
      U.edgeLinearCharge (nativeDel2 X (nativeGenerator s))=
        P.originalSingularSpinObstruction (nativeGenerator (f.comp s)) := by
    let G : ActualOriginalPhysicalSingularTriangleGauge (f.comp s) P.E := {
      F := B.readOnSimplex s
      V := ⟨fun j=>U.V (s (originalSingularPhysicalVertex 2 j)),fun j=>U.vnorm _,fun j=>U.vmat _⟩
      L := fun i=>U.E (s.comp (singularTriangleFace i))
      norm := fun i=>U.enorm _
      matrix := fun i x p hp=>U.emat (s.comp (singularTriangleFace i)) x p hp }
    have read (i : Fin 3) (j : Fin 2) :
        G.originalEndpointCharge i j=U.endpointCharge (s.comp (singularTriangleFace i)) j := by
      change actualNativeRelativeSpinSign
        (nativeSpinQProduct (U.V (s (originalSingularPhysicalVertex 2 (i.succAbove j))))
          (U.E (s.comp (singularTriangleFace i)) (originalSingularPhysicalVertex 1 j)))
        ((P.E (f.comp (s.comp (singularTriangleFace i)))).V.q j)=
          actualNativeRelativeSpinSign
          (nativeSpinQProduct (U.V (s (singularTriangleFace i (originalSingularPhysicalVertex 1 j))))
            (U.E (s.comp (singularTriangleFace i)) (originalSingularPhysicalVertex 1 j)))
          ((P.E (f.comp (s.comp (singularTriangleFace i)))).V.q j)
      rw [original_native_triangle_face_preserves_its_two_numbered_physical_vertices]
    rw [ActualOriginalPhysicalSingularSpinChoices.originalSingularSpinObstruction_generator,
      (P.G (f.comp s)).on_one_genuine_singular_triangle_a_change_of_the_original_physical_frame_or_any_of_its_vertex_lifts_does_not_change_the_total_native_charge
        G unit sym pos,ActualOriginalPhysicalSingularTriangleGauge.originalTriangleCharge,
      nativeDel2_on_pointed_simplex,map_sub,map_add]
    simp only [Fin.sum_univ_three,read,edgeLinearCharge_reads_true_genuine_edge,sub_eq_add_neg]
    have h : ∀ z : ZMod 2,-z=z := by decide
    simp only [h]
    ac_rfl
  apply Finsupp.lhom_ext
  intro s r
  have w : Finsupp.single s r=r • nativeGenerator s := by simp [nativeGenerator,Finsupp.smul_single]
  rw [w,map_smul,map_smul]
  simp only [LinearMap.comp_apply,nativeChainPush_on_generator,chargeAt]

theorem on_the_same_simply_connected_actual_subspace_the_exact_global_and_local_spin_edge_books_differ_by_one_true_vertex_correction
    [SimplyConnectedSpace X]
    (U : ActualOriginalFramedSpaceEdgeBook P B)
    (a : NativeChain M 1 →ₗ[ZMod 2] ZMod 2)
    (h : a.comp (nativeDel2 M)=P.originalSingularSpinObstruction)
    (unit : ∀ p x,x∈(A.chart p).target → o.sign p x*o.sign p x=1)
    (sym : ∀ p x,x∈(A.chart p).target→∀ i j,A.metric p x i j=A.metric p x j i)
    (pos : ∀ p x,x∈(A.chart p).target→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p x) v) :
    ∃ d : X→ZMod 2,∀e : C(NativeSimplex 1,X),
      a (nativeGenerator (f.comp e)) + U.endpointCharge e 0+U.endpointCharge e 1 =
        d (e (originalSingularPhysicalVertex 1 1))+d (e (originalSingularPhysicalVertex 1 0)) := by
  let q := a.comp (nativeChainPush f 1)+U.edgeLinearCharge
  have zero (s : C(NativeSimplex 2,X)) : q (nativeDel2 X (nativeGenerator s))=0 := by
    change a (nativeChainPush f 1 (nativeDel2 X (nativeGenerator s)))+
      U.edgeLinearCharge (nativeDel2 X (nativeGenerator s))=0
    rw [←nativeDel2_push,←LinearMap.comp_apply,h]
    have exactQ := DFunLike.congr_fun (U.this_same_original_vertex_and_edge_book_pays_the_restriction_of_the_identical_singular_obstruction
      unit sym pos) (nativeGenerator s)
    change U.edgeLinearCharge (nativeDel2 X (nativeGenerator s))=
      P.originalSingularSpinObstruction (nativeChainPush f 2 (nativeGenerator s)) at exactQ
    rw [exactQ,actual_native_double_sign_vanishes]
  let z (e : C(NativeSimplex 1,X)) := q (nativeGenerator e)
  have zz : IsSingularModTwoOneCocycle z := by
    intro s
    apply sub_eq_zero.mp
    have H := zero s
    rw [nativeDel2_on_pointed_simplex,map_sub,map_add] at H
    exact H
  obtain ⟨d,hd⟩ := the_mod_two_singular_one_cocycle_on_the_actual_simply_connected_space_is_its_vertex_coboundary z zz
  refine ⟨d,fun e=>?_⟩
  have H := hd e
  have m : ∀ z : ZMod 2,-z=z := by decide
  change a (nativeChainPush f 1 (nativeGenerator e))+U.edgeLinearCharge (nativeGenerator e)=_ at H
  rw [nativeChainPush_on_generator,edgeLinearCharge_reads_true_genuine_edge,sub_eq_add_neg,m] at H
  rw [add_assoc]
  exact H
end ActualOriginalFramedSpaceEdgeBook

#print axioms one_true_physical_frame_on_an_original_subspace_has_one_genuine_vertex_and_edge_quaternion_book
#print axioms ActualOriginalFramedSpaceEdgeBook.this_same_original_vertex_and_edge_book_pays_the_restriction_of_the_identical_singular_obstruction
#print axioms ActualOriginalFramedSpaceEdgeBook.on_the_same_simply_connected_actual_subspace_the_exact_global_and_local_spin_edge_books_differ_by_one_true_vertex_correction
end
end EMClassification.Tod3.SpinClifford
