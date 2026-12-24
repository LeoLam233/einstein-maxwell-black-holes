import C30RSeatSpin.OriginalPhysicalSingularTriangleOwnsItsActualEdgeQuaternionComparisons

/-! The mod-two cost of one genuine physical singular triangle is
independent of every choice made on that triangle once its three
original singular edge frames and their vertex lifts have been fixed.
This is comparison of actual rotations in the same physical charts,
not a prescribed choice of compatible frames on neighboring simplices. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Convexity Tod4 PairedGeometry RestHarmonic
open EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

theorem actual_native_quaternion_product_is_continuous_on_its_true_two_fields
    {X : Type*} [TopologicalSpace X] (q p : C(X,NativeSpinQuaternion)) :
    Continuous (fun x=>nativeSpinQProduct (q x) (p x)) := by
  have qs := q.continuous.fst
  have ps := p.continuous.fst
  have qv (i : Ix3) := (continuous_apply i).comp q.continuous.snd
  have pv (i : Ix3) := (continuous_apply i).comp p.continuous.snd
  have U (j : Ix3) : Continuous (fun x=>(q x).1*(p x).2 j+(p x).1*(q x).2 j) :=
    (qs.mul (pv j)).add (ps.mul (qv j))
  have V (j : Ix3) : Continuous (fun x=>cross3 (q x).2 (p x).2 j) := by
    fin_cases j
    · exact ((qv 1).mul (pv 2)).sub ((qv 2).mul (pv 1))
    · exact ((qv 2).mul (pv 0)).sub ((qv 0).mul (pv 2))
    · exact ((qv 0).mul (pv 1)).sub ((qv 1).mul (pv 0))
  exact ((qs.mul ps).sub
    ((((qv 0).mul (pv 0)).add ((qv 1).mul (pv 1))).add ((qv 2).mul (pv 2)))).prodMk
    (continuous_pi (fun j=>(U j).sub (V j)))

theorem actual_native_double_sign_vanishes (z : ZMod 2) : z+z=0 := by
  rcases actual_mod_two_zero_or_one z with z0|z1
  · rw [z0,zero_add]
  · rw [z1]; decide

namespace ActualOriginalPhysicalSingularTriangleGauge
variable {M : Type*} [TopologicalSpace M]
variable {A : ActualSpatialMetricAtlas M} {o : RestActualSpatialClosedOrientedTwo A}
variable {s : C(NativeSimplex 2,M)}
variable {E : ∀e : C(NativeSimplex 1,M),ActualOriginalPhysicalSingularEdgeFrame A o e}

theorem on_one_genuine_singular_triangle_a_change_of_the_original_physical_frame_or_any_of_its_vertex_lifts_does_not_change_the_total_native_charge
    (G P : ActualOriginalPhysicalSingularTriangleGauge s E)
    (unit : ∀ p x,x∈(A.chart p).target → o.sign p x*o.sign p x=1)
    (sym : ∀ p x,x∈(A.chart p).target→∀ i j,A.metric p x i j=A.metric p x j i)
    (pos : ∀ p x,x∈(A.chart p).target→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p x) v) :
    G.originalTriangleCharge=P.originalTriangleCharge := by
  obtain ⟨R,hR,_⟩ := every_two_original_physical_frames_of_one_genuine_singular_simplex_have_one_continuous_native_comparison_rotation
    A o G.F P.F unit sym pos
  obtain ⟨U,hU⟩ := actual_any_genuine_singular_comparison_rotation_has_a_continuous_unit_quaternion_lift R hR.1
  let L (i : Fin 3) : C(NativeSimplex 1,NativeSpinQuaternion) :=
    ⟨fun x=>nativeSpinQProduct (U (singularTriangleFace i x)) (P.L i x),
      actual_native_quaternion_product_is_continuous_on_its_true_two_fields
        (U.comp (singularTriangleFace i)) (P.L i)⟩
  have lm (i : Fin 3) (x : NativeSimplex 1) :
      nativeSpinQNorm (L i x)=1 ∧ nativeSpinQMatrix (L i x)=nativeSpinQMatrix (G.L i x) := by
    let y := singularTriangleFace i x
    let p := s y
    have face : s y∈(A.chart p).source := A.memSource p
    constructor
    · change nativeSpinQNorm (nativeSpinQProduct (U y) (P.L i x))=1
      rw [actual_spin_quaternion_norm_product,(hU y).1,P.norm,mul_one]
    · change nativeSpinQMatrix (nativeSpinQProduct (U y) (P.L i x))=nativeSpinQMatrix (G.L i x)
      rw [actual_spin_quaternion_real_rotation_composes,(hU y).2,hR.2 p y face,P.matrix i x p face,
        G.matrix i x p face]
      change ((G.F.mat p y).transpose*P.F.mat p y)*((P.F.mat p y).transpose*
          (E (s.comp (singularTriangleFace i))).F.mat p x)=
        (G.F.mat p y).transpose*(E (s.comp (singularTriangleFace i))).F.mat p x
      have inv := actual_physical_unit_matrix_has_both_transpose_inverse_laws _
        (P.F.orthogonal p y face) (P.F.positive_det p y face)
      rw [Matrix.mul_assoc (G.F.mat p y).transpose,←Matrix.mul_assoc (P.F.mat p y),inv,Matrix.one_mul]
  let eSign (i : Fin 3) (j : Fin 2) : ZMod 2 :=
    actualNativeRelativeSpinSign (G.L i (originalSingularPhysicalVertex 1 j))
      (L i (originalSingularPhysicalVertex 1 j))
  have eSame (i : Fin 3) : eSign i 1=eSign i 0 := by
    obtain ⟨Q,hQ,_⟩ := every_two_original_physical_frames_of_one_genuine_singular_simplex_have_one_continuous_native_comparison_rotation
      A o (G.F.pull (singularTriangleFace i)) (E (s.comp (singularTriangleFace i))).F unit sym pos
    have g (x : NativeSimplex 1) : nativeSpinQNorm (G.L i x)=1 ∧ nativeSpinQMatrix (G.L i x)=Q x :=
      ⟨G.norm i x,(G.matrix i x (s (singularTriangleFace i x)) (A.memSource _)).trans
        (hQ.2 (s (singularTriangleFace i x)) x (A.memSource _)).symm⟩
    have l (x : NativeSimplex 1) : nativeSpinQNorm (L i x)=1 ∧ nativeSpinQMatrix (L i x)=Q x :=
      ⟨(lm i x).1,(lm i x).2.trans (g x).2⟩
    let v₀ := originalSingularPhysicalVertex 1 0
    let v₁ := originalSingularPhysicalVertex 1 1
    have zero := actual_native_edge_charge_is_independent_of_the_lift_of_its_own_true_rotation Q
      (G.L i) (L i) g l (L i v₀) (L i v₁) (l v₀).1 (l v₁).1 (l v₀).2 (l v₁).2
    change eSign i 0+eSign i 1=
      actualNativeRelativeSpinSign (L i v₀) (L i v₀)+actualNativeRelativeSpinSign (L i v₁) (L i v₁) at zero
    rw [actual_native_relative_spin_sign_self _ (l v₀).1,
      actual_native_relative_spin_sign_self _ (l v₁).1,zero_add] at zero
    calc
      eSign i 1=0+eSign i 1 := (zero_add _).symm
      _=(eSign i 0+eSign i 0)+eSign i 1 := by rw [actual_native_double_sign_vanishes]
      _=eSign i 0+(eSign i 0+eSign i 1) := add_assoc _ _ _
      _=eSign i 0 := by rw [zero,add_zero]
  let V (j : Fin 3) := nativeSpinQProduct (G.V.q j) (U (originalSingularPhysicalVertex 2 j))
  have vm (j : Fin 3) : nativeSpinQNorm (V j)=1 ∧ nativeSpinQMatrix (V j)=nativeSpinQMatrix (P.V.q j) := by
    let y := originalSingularPhysicalVertex 2 j
    let p := s y
    have hp : s y∈(A.chart p).source := A.memSource p
    constructor
    · change nativeSpinQNorm (nativeSpinQProduct (G.V.q j) (U y))=1
      rw [actual_spin_quaternion_norm_product,G.V.norm,(hU y).1,mul_one]
    · change nativeSpinQMatrix (nativeSpinQProduct (G.V.q j) (U y))=nativeSpinQMatrix (P.V.q j)
      rw [actual_spin_quaternion_real_rotation_composes,G.V.matrix,(hU y).2,hR.2 p y hp,P.V.matrix]
      change G.F.mat p y*((G.F.mat p y).transpose*P.F.mat p y)=P.F.mat p y
      rw [←Matrix.mul_assoc,actual_physical_unit_matrix_has_both_transpose_inverse_laws _
        (G.F.orthogonal p y hp) (G.F.positive_det p y hp),Matrix.one_mul]
  let d (j : Fin 3) := actualNativeRelativeSpinSign (V j) (P.V.q j)
  have cost (i : Fin 3) (j : Fin 2) :
      G.originalEndpointCharge i j=eSign i j+d (i.succAbove j)+P.originalEndpointCharge i j := by
    let x := originalSingularPhysicalVertex 1 j
    let y := originalSingularPhysicalVertex 2 (i.succAbove j)
    have xy : singularTriangleFace i x=y :=
      original_native_triangle_face_preserves_its_two_numbered_physical_vertices i j
    let key := (E (s.comp (singularTriangleFace i))).V.q j
    let B := nativeSpinQProduct (G.V.q (i.succAbove j)) (L i x)
    have bn : nativeSpinQNorm B=1 := by
      change nativeSpinQNorm (nativeSpinQProduct (G.V.q (i.succAbove j)) (L i x))=1
      rw [actual_spin_quaternion_norm_product,G.V.norm,(lm i x).1,mul_one]
    have gB : nativeSpinQMatrix (G.originalEndpointProduct i j)=nativeSpinQMatrix B := by
      change nativeSpinQMatrix (nativeSpinQProduct (G.V.q (i.succAbove j)) (G.L i x))=
        nativeSpinQMatrix (nativeSpinQProduct (G.V.q (i.succAbove j)) (L i x))
      rw [actual_spin_quaternion_real_rotation_composes,actual_spin_quaternion_real_rotation_composes,(lm i x).2]
    have B' : B=nativeSpinQProduct (V (i.succAbove j)) (P.L i x) := by
      change nativeSpinQProduct (G.V.q (i.succAbove j))
        (nativeSpinQProduct (U (singularTriangleFace i x)) (P.L i x))=
          nativeSpinQProduct (nativeSpinQProduct (G.V.q (i.succAbove j)) (U y)) (P.L i x)
      rw [xy,actual_spin_quaternion_product_assoc]
    have bP : nativeSpinQMatrix B=nativeSpinQMatrix (P.originalEndpointProduct i j) := by
      rw [B']
      change nativeSpinQMatrix (nativeSpinQProduct (V (i.succAbove j)) (P.L i x))=
        nativeSpinQMatrix (nativeSpinQProduct (P.V.q (i.succAbove j)) (P.L i x))
      calc
        _=nativeSpinQMatrix (V (i.succAbove j))*nativeSpinQMatrix (P.L i x) :=
          actual_spin_quaternion_real_rotation_composes _ _
        _=nativeSpinQMatrix (P.V.q (i.succAbove j))*nativeSpinQMatrix (P.L i x) := by
          rw [(vm (i.succAbove j)).2]
        _=_ := (actual_spin_quaternion_real_rotation_composes _ _).symm
    have sG : actualNativeRelativeSpinSign (G.originalEndpointProduct i j) B=eSign i j := by
      have h := actual_native_relative_spin_sign_of_the_same_two_quaternion_products
        (G.V.norm (i.succAbove j)) (G.V.norm (i.succAbove j)) (G.norm i x) (lm i x).1
        rfl (lm i x).2.symm
      simpa only [originalEndpointProduct,B,eSign,actual_native_relative_spin_sign_self _
        (G.V.norm (i.succAbove j)),zero_add] using h
    have sP : actualNativeRelativeSpinSign B (P.originalEndpointProduct i j)=d (i.succAbove j) := by
      rw [B']
      have h := actual_native_relative_spin_sign_of_the_same_two_quaternion_products
        (vm (i.succAbove j)).1 (P.V.norm (i.succAbove j)) (P.norm i x) (P.norm i x)
        (vm (i.succAbove j)).2 rfl
      simpa only [originalEndpointProduct,d,actual_native_relative_spin_sign_self _ (P.norm i x),add_zero] using h
    have g := G.original_endpoint_product_is_the_same_actual_unit_rotation i j
    have p := P.original_endpoint_product_is_the_same_actual_unit_rotation i j
    have kn : nativeSpinQNorm key=1 := (E (s.comp (singularTriangleFace i))).V.norm j
    change actualNativeRelativeSpinSign (G.originalEndpointProduct i j) key=_
    rw [←actual_native_relative_spin_sign_trans g.1 bn kn gB (bP.trans p.2),
      ←actual_native_relative_spin_sign_trans bn p.1 kn bP p.2,sG,sP]
    change eSign i j+(d (i.succAbove j)+P.originalEndpointCharge i j)=_
    rw [add_assoc]
  have a00 : (0 : Fin 3).succAbove (0 : Fin 2)=1 := by decide
  have a01 : (0 : Fin 3).succAbove (1 : Fin 2)=2 := by decide
  have a10 : (1 : Fin 3).succAbove (0 : Fin 2)=0 := by decide
  have a11 : (1 : Fin 3).succAbove (1 : Fin 2)=2 := by decide
  have a20 : (2 : Fin 3).succAbove (0 : Fin 2)=0 := by decide
  have a21 : (2 : Fin 3).succAbove (1 : Fin 2)=1 := by decide
  unfold originalTriangleCharge
  simp only [Fin.sum_univ_three,cost 0 0,cost 0 1,cost 1 0,cost 1 1,cost 2 0,cost 2 1,
    eSame,a00,a01,a10,a11,a20,a21]
  calc
    _=(eSign 0 0+eSign 0 0)+(eSign 1 0+eSign 1 0)+(eSign 2 0+eSign 2 0)+
        (d 0+d 0)+(d 1+d 1)+(d 2+d 2)+
        ((P.originalEndpointCharge 0 0+P.originalEndpointCharge 0 1)+
          (P.originalEndpointCharge 1 0+P.originalEndpointCharge 1 1)+
          (P.originalEndpointCharge 2 0+P.originalEndpointCharge 2 1)) := by ac_rfl
    _=_ := by simp only [actual_native_double_sign_vanishes,zero_add]

end ActualOriginalPhysicalSingularTriangleGauge

#print axioms ActualOriginalPhysicalSingularTriangleGauge.on_one_genuine_singular_triangle_a_change_of_the_original_physical_frame_or_any_of_its_vertex_lifts_does_not_change_the_total_native_charge
end
end EMClassification.Tod3.SpinClifford
