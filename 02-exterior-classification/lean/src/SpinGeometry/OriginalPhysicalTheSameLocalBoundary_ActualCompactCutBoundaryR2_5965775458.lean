import C30RSeatSpin.OriginalPhysicalSingularSmallChainsCarryExactlyTheOriginalSecondHomology
import C30RSeatSpin.OriginalPhysicalSingularObstructionIsClosedAndExactOnItsOwnFramedSubspaces

/-! A global stable frame on the boundary is stronger than is needed.
A continuous Spin comparison of its actual local stable frames already
cancels the same singular obstruction. Choose the gauge at each true
vertex once; changing the room of a small edge changes its two endpoint
signs by the same central sign. The native subdivision homotopy then
pays all ordinary singular two-cycles on this very boundary. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Tod4 PairedGeometry RestHarmonic
open EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

variable {X Y I : Type*} [TopologicalSpace X] [TopologicalSpace Y]

structure ActualOriginalLocalBoundarySpinFrames
    (A : ActualSpatialMetricAtlas X) (o : RestActualSpatialClosedOrientedTwo A) (f : C(Y,X)) (I : Type*) where
  U : I→Set Y
  open_U : ∀ i,IsOpen (U i)
  cover : ∀ y,∃ i,y∈U i
  mat : I→X→Y→SpinRealMatrix
  cont : ∀ i p,ContinuousOn (mat i p) (U i∩f ⁻¹' (A.chart p).source)
  ortho : ∀ i p y,y∈U i→f y∈(A.chart p).source→(mat i p y).transpose*mat i p y=1
  det : ∀ i p y,y∈U i→f y∈(A.chart p).source→(mat i p y).det=1
  chart : ∀ i p q y,y∈U i→f y∈(A.chart p).source→f y∈(A.chart q).source→
    mat i q y=A.signedSpinRotation o p q (A.chart p (f y))*mat i p y
  spin : I→I→Y→NativeSpinQuaternion
  spin_cont : ∀ i j,ContinuousOn (spin i j) (U i∩U j)
  spin_norm : ∀ i j y,y∈U i→y∈U j→nativeSpinQNorm (spin i j y)=1
  comparison : ∀ i j p y,y∈U i→y∈U j→f y∈(A.chart p).source→
    mat j p y=mat i p y*nativeSpinQMatrix (spin i j y)
  spin_cocycle : ∀ i j k y,y∈U i→y∈U j→y∈U k→
    nativeSpinQProduct (spin i j y) (spin j k y)=spin i k y

namespace ActualOriginalLocalBoundarySpinFrames
variable {A : ActualSpatialMetricAtlas X} {o : RestActualSpatialClosedOrientedTwo A} {f : C(Y,X)}
variable (B : ActualOriginalLocalBoundarySpinFrames A o f I)

def sameOriginalSmallSimplexFrame {n : ℕ} (e : C(NativeSimplex n,Y)) (i : I) (h : range e⊆B.U i) :
    ActualNativeSingularSimplexPhysicalFrame A o (f.comp e) where
  mat := fun p x=>B.mat i p (e x)
  continuous := fun p=>(B.cont i p).comp e.continuous.continuousOn (fun x hx=>⟨h ⟨x,rfl⟩,hx⟩)
  orthogonal := fun p x hx=>B.ortho i p (e x) (h ⟨x,rfl⟩) hx
  positive_det := fun p x hx=>B.det i p (e x) (h ⟨x,rfl⟩) hx
  same_frame := fun p q x hp hq=>B.chart i p q (e x) (h ⟨x,rfl⟩) hp hq

private theorem the_two_lifts_of_one_original_edge_rotation_differ_by_one_constant_central_sign
    (C : C(NativeSimplex 1,SpinRealMatrix))
    (L R : C(NativeSimplex 1,NativeSpinQuaternion))
    (l : ∀x,nativeSpinQNorm (L x)=1 ∧ nativeSpinQMatrix (L x)=C x)
    (r : ∀x,nativeSpinQNorm (R x)=1 ∧ nativeSpinQMatrix (R x)=C x) :
    ∃ d : ZMod 2,∀x,L x=actualSpinLiftSign d (R x) := by
  let x₀ := originalSingularPhysicalVertex 1 0
  let d := actualNativeRelativeSpinSign (L x₀) (R x₀)
  let R' : C(NativeSimplex 1,NativeSpinQuaternion) :=
    ⟨fun x=>actualSpinLiftSign d (R x),by
      by_cases h : d=0
      · simpa [actualSpinLiftSign,h] using R.continuous
      · simp only [actualSpinLiftSign,h,ite_false]
        change Continuous (-(R : NativeSimplex 1→NativeSpinQuaternion))
        exact R.continuous.neg⟩
  have SO (x : NativeSimplex 1) : (C x).transpose*C x=1 ∧ (C x).det=1 := by
    rw [←(l x).2,actual_c30r_spin_quaternion_matrix_real_frame,actual_c30r_spin_quaternion_matrix_det,
      (l x).1,one_pow,one_pow,one_smul]
    exact ⟨rfl,rfl⟩
  obtain ⟨F,_,uniq⟩ := actual_rotation_of_a_genuine_singular_simplex_lifts_uniquely_with_its_original_value
    1 C SO x₀ (L x₀) (l x₀).1 (l x₀).2
  have dR (x : NativeSimplex 1) : nativeSpinQNorm (R' x)=1 ∧ nativeSpinQMatrix (R' x)=C x :=
    let p := actual_spin_lift_sign_preserves_physical_matrix d (R x)
    ⟨p.1.trans (r x).1,p.2.trans (r x).2⟩
  have anchor : R' x₀=L x₀ :=
    (actual_native_relative_spin_sign_reads (L x₀) (R x₀) (l x₀).1 (r x₀).1
      ((l x₀).2.trans (r x₀).2.symm)).2
  have eq : L=R' := (uniq L ⟨l,rfl⟩).trans (uniq R' ⟨dR,anchor⟩).symm
  exact ⟨d,fun x=>congrArg (fun G : C(NativeSimplex 1,NativeSpinQuaternion)=>G x) eq⟩

private theorem a_central_sign_can_be_read_after_the_same_left_quaternion_product
    (d : ZMod 2) (q r : NativeSpinQuaternion) :
    nativeSpinQProduct q (actualSpinLiftSign d r)=actualSpinLiftSign d (nativeSpinQProduct q r) := by
  by_cases h : d=0
  · simp [actualSpinLiftSign,h]
  · simp [actualSpinLiftSign,h,actual_spin_quaternion_product_neg_right]

theorem the_actual_local_boundary_spin_frames_give_one_cochain_on_the_native_small_triangles_of_their_own_open_cover
    (P : ActualOriginalPhysicalSingularSpinChoices A o)
    (unit : ∀ p x,x∈(A.chart p).target → o.sign p x*o.sign p x=1)
    (sym : ∀ p x,x∈(A.chart p).target→∀ i j,A.metric p x i j=A.metric p x j i)
    (pos : ∀ p x,x∈(A.chart p).target→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p x) v) :
    ∃ a : NativeChain Y 1→ₗ[ZMod 2] ZMod 2,
      ∀ s : C(NativeSimplex 2,Y),(∃i,range s⊆B.U i) →
        P.originalSingularSpinObstruction (nativeGenerator (f.comp s))=a (nativeDel2 Y (nativeGenerator s)) := by
  classical
  choose pick contains using B.cover
  have vertex (y : Y) : ∃ q,nativeSpinQNorm q=1 ∧ nativeSpinQMatrix q=B.mat (pick y) (f y) y :=
    one_actual_oriented_physical_rotation_has_a_unit_quaternion _ (B.ortho _ _ _ (contains _) (A.memSource _))
      (B.det _ _ _ (contains _) (A.memSource _))
  choose V Vread using vertex
  let W (i : I) (y : Y) := nativeSpinQProduct (V y) (B.spin (pick y) i y)
  have wRead (i : I) (y : Y) (hy : y∈B.U i) :
      nativeSpinQNorm (W i y)=1 ∧ nativeSpinQMatrix (W i y)=B.mat i (f y) y := by
    change nativeSpinQNorm (nativeSpinQProduct (V y) (B.spin (pick y) i y))=1 ∧
      nativeSpinQMatrix (nativeSpinQProduct (V y) (B.spin (pick y) i y))=B.mat i (f y) y
    rw [actual_spin_quaternion_norm_product,(Vread y).1,B.spin_norm _ _ _ (contains y) hy,mul_one,
      actual_spin_quaternion_real_rotation_composes,(Vread y).2,B.comparison (pick y) i _ _ (contains y) hy (A.memSource _)]
    exact ⟨rfl,rfl⟩
  have wComp (i j : I) (y : Y) (hi : y∈B.U i) (hj : y∈B.U j) :
      nativeSpinQProduct (W j y) (B.spin j i y)=W i y := by
    unfold W
    rw [actual_spin_quaternion_product_assoc,B.spin_cocycle (pick y) j i y (contains y) hj hi]
  have edge (e : C(NativeSimplex 1,Y)) (i : I) (h : range e⊆B.U i) :
      ∃ Q : C(NativeSimplex 1,NativeSpinQuaternion),
        (∀x,nativeSpinQNorm (Q x)=1) ∧
        ∀x p,f (e x)∈(A.chart p).source→nativeSpinQMatrix (Q x)=
          (B.mat i p (e x)).transpose*(P.E (f.comp e)).F.mat p x := by
    obtain ⟨R,rd,_⟩ := every_two_original_physical_frames_of_one_genuine_singular_simplex_have_one_continuous_native_comparison_rotation
      A o (B.sameOriginalSmallSimplexFrame e i h) (P.E (f.comp e)).F unit sym pos
    obtain ⟨Q,hQ⟩ := actual_any_genuine_singular_comparison_rotation_has_a_continuous_unit_quaternion_lift R rd.1
    exact ⟨Q,fun x=>(hQ x).1,fun x p hp=>(hQ x).2.trans (rd.2 p x hp)⟩
  choose Q Qnorm Qread using edge
  let pay (e : C(NativeSimplex 1,Y)) (i : I) (h : range e⊆B.U i) (j : Fin 2) :=
    nativeSpinQProduct (W i (e (originalSingularPhysicalVertex 1 j)))
      (Q e i h (originalSingularPhysicalVertex 1 j))
  let charge (e : C(NativeSimplex 1,Y)) (i : I) (h : range e⊆B.U i) (j : Fin 2) :=
    actualNativeRelativeSpinSign (pay e i h j) ((P.E (f.comp e)).V.q j)
  have payment (e : C(NativeSimplex 1,Y)) (i : I) (h : range e⊆B.U i) (j : Fin 2) :
      nativeSpinQNorm (pay e i h j)=1 ∧
      nativeSpinQMatrix (pay e i h j)=nativeSpinQMatrix ((P.E (f.comp e)).V.q j) := by
    let x := originalSingularPhysicalVertex 1 j
    let y := e x
    let p := f y
    have hy : y∈B.U i := h ⟨x,rfl⟩
    have hp : p∈(A.chart p).source := A.memSource p
    change nativeSpinQNorm (nativeSpinQProduct (W i y) (Q e i h x))=1 ∧ _
    rw [actual_spin_quaternion_norm_product,(wRead i y hy).1,Qnorm e i h x,mul_one]
    constructor
    · rfl
    · change nativeSpinQMatrix (nativeSpinQProduct (W i y) (Q e i h x))=_
      rw [actual_spin_quaternion_real_rotation_composes,(wRead i y hy).2,Qread e i h x p hp,
        ←Matrix.mul_assoc,actual_physical_unit_matrix_has_both_transpose_inverse_laws _
          (B.ortho i p y hy hp) (B.det i p y hy hp),Matrix.one_mul]
      exact ((P.E (f.comp e)).V.matrix j).symm
  have agree (e : C(NativeSimplex 1,Y)) (i j : I) (hi : range e⊆B.U i) (hj : range e⊆B.U j) :
      charge e i hi 0+charge e i hi 1=charge e j hj 0+charge e j hj 1 := by
    let S : C(NativeSimplex 1,NativeSpinQuaternion) :=
      ⟨fun x=>B.spin j i (e x),(B.spin_cont j i).comp_continuous e.continuous (fun x=>⟨hj ⟨x,rfl⟩,hi ⟨x,rfl⟩⟩)⟩
    let Q' : C(NativeSimplex 1,NativeSpinQuaternion) :=
      ⟨fun x=>nativeSpinQProduct (S x) (Q e i hi x),actual_native_quaternion_product_is_continuous_on_its_true_two_fields S (Q e i hi)⟩
    let M : C(NativeSimplex 1,SpinRealMatrix) := ⟨fun x=>nativeSpinQMatrix (Q e j hj x),by
      have pc : Continuous nativeSpinQMatrix := by
        apply continuous_matrix
        intro k l
        fin_cases k <;> fin_cases l <;>
          simp [nativeSpinQMatrix,nativeSpinQRotate,dot,cross3,Matrix.one_apply,Matrix.vecHead,Matrix.vecTail] <;>
          fun_prop
      exact pc.comp (Q e j hj).continuous⟩
    have qlift (x : NativeSimplex 1) : nativeSpinQNorm (Q' x)=1 ∧ nativeSpinQMatrix (Q' x)=M x := by
      let y := e x
      let p := f y
      have py : p∈(A.chart p).source := A.memSource p
      have dom_i : y∈B.U i := hi ⟨x,rfl⟩
      have dom_j : y∈B.U j := hj ⟨x,rfl⟩
      change nativeSpinQNorm (nativeSpinQProduct (B.spin j i y) (Q e i hi x))=1 ∧ _
      rw [actual_spin_quaternion_norm_product,B.spin_norm j i y dom_j dom_i,Qnorm e i hi x,mul_one]
      constructor
      · rfl
      · change nativeSpinQMatrix (nativeSpinQProduct (B.spin j i y) (Q e i hi x))=
          nativeSpinQMatrix (Q e j hj x)
        rw [actual_spin_quaternion_real_rotation_composes,Qread e i hi x p py,Qread e j hj x p py]
        have rot : nativeSpinQMatrix (B.spin j i y)=(B.mat j p y).transpose*B.mat i p y := by
          rw [B.comparison j i p y dom_j dom_i py,←Matrix.mul_assoc,B.ortho j p y dom_j py,Matrix.one_mul]
        rw [rot,Matrix.mul_assoc,←Matrix.mul_assoc (B.mat i p y),
          actual_physical_unit_matrix_has_both_transpose_inverse_laws _ (B.ortho i p y dom_i py) (B.det i p y dom_i py),
          Matrix.one_mul]
    obtain ⟨d,changed⟩ := the_two_lifts_of_one_original_edge_rotation_differ_by_one_constant_central_sign
      M (Q e j hj) Q' (fun x=>⟨Qnorm e j hj x,rfl⟩) qlift
    have samePay (k : Fin 2) : pay e j hj k=actualSpinLiftSign d (pay e i hi k) := by
      let x := originalSingularPhysicalVertex 1 k
      let y := e x
      change nativeSpinQProduct (W j y) (Q e j hj x)=
        actualSpinLiftSign d (nativeSpinQProduct (W i y) (Q e i hi x))
      rw [changed x,a_central_sign_can_be_read_after_the_same_left_quaternion_product]
      change actualSpinLiftSign d (nativeSpinQProduct (W j y) (nativeSpinQProduct (B.spin j i y) (Q e i hi x)))=_
      rw [←actual_spin_quaternion_product_assoc,wComp i j y (hi ⟨x,rfl⟩) (hj ⟨x,rfl⟩)]
    have sign (k : Fin 2) : charge e j hj k=d+charge e i hi k := by
      change actualNativeRelativeSpinSign (pay e j hj k) ((P.E (f.comp e)).V.q k)=_
      rw [samePay,actual_native_relative_spin_sign_under_a_signed_quaternion
        (payment e i hi k).1 ((P.E (f.comp e)).V.norm k) (payment e i hi k).2]
    rw [sign 0,sign 1]
    calc
      _=(d+d)+(charge e i hi 0+charge e i hi 1) := by rw [actual_native_double_sign_vanishes,zero_add]
      _=_ := by ac_rfl
  let val (e : C(NativeSimplex 1,Y)) : ZMod 2 :=
    if h : ∃i,range e⊆B.U i then charge e (Classical.choose h) (Classical.choose_spec h) 0 +
      charge e (Classical.choose h) (Classical.choose_spec h) 1 else 0
  let a : NativeChain Y 1→ₗ[ZMod 2] ZMod 2 :=
    Finsupp.lsum (ZMod 2) (fun e=>LinearMap.toSpanSingleton (ZMod 2) _ (val e))
  have ar (e : C(NativeSimplex 1,Y)) (i : I) (hi : range e⊆B.U i) :
      a (nativeGenerator e)=charge e i hi 0+charge e i hi 1 := by
    dsimp only [a]
    rw [nativeGenerator,Finsupp.lsum_single,LinearMap.toSpanSingleton_apply_one]
    unfold val
    rw [dif_pos (show ∃j,range e⊆B.U j from ⟨i,hi⟩)]
    exact agree e _ i _ hi
  refine ⟨a,?_⟩
  intro u small
  obtain ⟨i,hi⟩ := small
  have fe (j : Fin 3) : range (u.comp (singularTriangleFace j))⊆B.U i :=
    fun _ ⟨x,hx⟩=>hi ⟨singularTriangleFace j x,hx⟩
  let T : ActualOriginalPhysicalSingularTriangleGauge (f.comp u) P.E := {
    F := B.sameOriginalSmallSimplexFrame u i hi
    V := ⟨fun j=>W i (u (originalSingularPhysicalVertex 2 j)),
      fun j=>(wRead i _ (hi ⟨originalSingularPhysicalVertex 2 j,rfl⟩)).1,
      fun j=>(wRead i _ (hi ⟨originalSingularPhysicalVertex 2 j,rfl⟩)).2⟩
    L := fun j=>Q (u.comp (singularTriangleFace j)) i (fe j)
    norm := fun j x=>Qnorm _ _ _ x
    matrix := fun j x p hp=>Qread _ _ _ x p hp }
  have readT (j : Fin 3) (k : Fin 2) :
      T.originalEndpointCharge j k=charge (u.comp (singularTriangleFace j)) i (fe j) k := by
    change actualNativeRelativeSpinSign
      (nativeSpinQProduct (W i (u (originalSingularPhysicalVertex 2 (j.succAbove k))))
        (Q (u.comp (singularTriangleFace j)) i (fe j) (originalSingularPhysicalVertex 1 k)))
      ((P.E ((f.comp u).comp (singularTriangleFace j))).V.q k) =
      actualNativeRelativeSpinSign
      (nativeSpinQProduct (W i (u (singularTriangleFace j (originalSingularPhysicalVertex 1 k))))
        (Q (u.comp (singularTriangleFace j)) i (fe j) (originalSingularPhysicalVertex 1 k)))
      ((P.E (f.comp (u.comp (singularTriangleFace j)))).V.q k)
    rw [original_native_triangle_face_preserves_its_two_numbered_physical_vertices,ContinuousMap.comp_assoc]
  rw [P.originalSingularSpinObstruction_generator,
    (P.G (f.comp u)).on_one_genuine_singular_triangle_a_change_of_the_original_physical_frame_or_any_of_its_vertex_lifts_does_not_change_the_total_native_charge
      T unit sym pos,ActualOriginalPhysicalSingularTriangleGauge.originalTriangleCharge,
    nativeDel2_on_pointed_simplex,map_sub,map_add,ar _ i (fe 0),ar _ i (fe 1),ar _ i (fe 2)]
  simp only [Fin.sum_univ_three,readT,sub_eq_add_neg]
  have neg : ∀d : ZMod 2,-d=d := by decide
  simp only [neg]
  ac_rfl

include B in
theorem the_actual_local_boundary_spin_frames_kill_the_same_native_singular_obstruction_on_every_original_boundary_two_cycle
    (P : ActualOriginalPhysicalSingularSpinChoices A o)
    (unit : ∀ p x,x∈(A.chart p).target → o.sign p x*o.sign p x=1)
    (sym : ∀ p x,x∈(A.chart p).target→∀ i j,A.metric p x i j=A.metric p x j i)
    (pos : ∀ p x,x∈(A.chart p).target→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p x) v)
    (diff : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q)
      ((A.chart p).target∩(A.chart p).symm ⁻¹' (A.chart q).source))
    (z : NativeChain Y 2) (closed : nativeDel2 Y z=0) :
    P.originalSingularSpinObstruction (nativeChainPush f 2 z)=0 := by
  obtain ⟨a,ar⟩ := B.the_actual_local_boundary_spin_frames_give_one_cochain_on_the_native_small_triangles_of_their_own_open_cover
    P unit sym pos
  let F := P.originalSingularSpinObstruction.comp (nativeChainPush f 2)
  have h : originalSmallSingularChains B.U 2 ≤ (F-a.comp (nativeDel2 Y)).ker := by
    apply Submodule.span_le.mpr
    rintro u ⟨s,h,rfl⟩
    change F (nativeGenerator s)-a (nativeDel2 Y (nativeGenerator s))=0
    change P.originalSingularSpinObstruction (nativeChainPush f 2 (nativeGenerator s))-
      a (nativeDel2 Y (nativeGenerator s))=0
    rw [nativeChainPush_on_generator,ar s h,sub_self]
  obtain ⟨s,hs,sc,w,e⟩ := every_actual_original_two_cycle_is_homologous_to_a_true_small_cycle_of_the_same_cover
    B.U B.open_U B.cover z closed
  have es : F s=0 := by
    have v : F s-a (nativeDel2 Y s)=0 := h hs
    rwa [sc,map_zero,sub_zero] at v
  change F z=0
  rw [e,map_add,es,zero_add]
  change P.originalSingularSpinObstruction (nativeChainPush f 2 (nativeDel3 Y w))=0
  rw [←nativeDel3_push]
  exact P.the_original_singular_spin_obstruction_is_an_actual_mod_two_two_cocycle_on_all_genuine_tetrahedra unit sym pos diff _

#print axioms the_actual_local_boundary_spin_frames_give_one_cochain_on_the_native_small_triangles_of_their_own_open_cover
#print axioms the_actual_local_boundary_spin_frames_kill_the_same_native_singular_obstruction_on_every_original_boundary_two_cycle
end ActualOriginalLocalBoundarySpinFrames
end
end EMClassification.Tod3.SpinClifford
