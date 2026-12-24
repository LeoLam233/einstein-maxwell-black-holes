import C30RSeatSpin.OriginalPhysicalRotationLiftOnTrueSingularSimplices
import integration_tod3.SpinActualPhysicalPreliftCorrection

/-! Exact endpoint transport in the native double cover. For a continuous
real rotation over an original singular edge, its endpoint discrepancy
is independent of the chosen lift of the rotation. It is covariant under
quaternion gauge multiplication, and all charges use the same native
two-element kernel. This is the algebra in the singular spin obstruction,
not an assertion that the obstruction of the original core is zero. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Convexity PairedGeometry
open EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false

theorem one_actual_oriented_physical_rotation_has_a_unit_quaternion
    (B : SpinRealMatrix) (ortho : B.transpose*B=1) (pos : B.det=1) :
    ∃ Q : NativeSpinQuaternion,nativeSpinQNorm Q=1 ∧ nativeSpinQMatrix Q=B := by
  obtain ⟨q,_,_,read⟩ := actual_spin_local_lift_for_every_oriented_frame_overlap
    (fun _ : ℝ=>B) (0 : ℝ) (fun _ _=>contDiffAt_const)
    (Eventually.of_forall fun _=>ortho) pos
  exact ⟨q 0,read.self_of_nhds⟩

private theorem spin_sign_acts_as_comparison
    {q p : NativeSpinQuaternion}
    (hq : nativeSpinQNorm q=1) (hp : nativeSpinQNorm p=1)
    (same : nativeSpinQMatrix q=nativeSpinQMatrix p) :
    actualSpinLiftSign (actualNativeRelativeSpinSign q p) p=q :=
  (actual_native_relative_spin_sign_reads q p hq hp same).2

theorem actual_native_relative_spin_sign_self (p : NativeSpinQuaternion)
    (hp : nativeSpinQNorm p=1) :
    actualNativeRelativeSpinSign p p=0 := by
  apply actual_spin_lift_sign_injective p hp
  simpa only [actualSpinLiftSign,ite_true] using spin_sign_acts_as_comparison hp hp rfl

theorem actual_native_relative_spin_sign_under_a_signed_quaternion
    {q p : NativeSpinQuaternion}
    (hq : nativeSpinQNorm q=1) (hp : nativeSpinQNorm p=1)
    (same : nativeSpinQMatrix q=nativeSpinQMatrix p) (d : ZMod 2) :
    actualNativeRelativeSpinSign (actualSpinLiftSign d q) p=d+actualNativeRelativeSpinSign q p := by
  have sn := actual_spin_lift_sign_preserves_physical_matrix d q
  apply actual_spin_lift_sign_injective p hp
  calc
    _=actualSpinLiftSign d q := spin_sign_acts_as_comparison (sn.1.trans hq) hp (sn.2.trans same)
    _=actualSpinLiftSign d (actualSpinLiftSign (actualNativeRelativeSpinSign q p) p) := by
      rw [spin_sign_acts_as_comparison hq hp same]
    _=_ := actual_spin_lift_sign_add _ _ _

theorem actual_native_relative_spin_sign_of_the_same_two_quaternion_products
    {q₁ p₁ q₂ p₂ : NativeSpinQuaternion}
    (hq₁ : nativeSpinQNorm q₁=1) (hp₁ : nativeSpinQNorm p₁=1)
    (hq₂ : nativeSpinQNorm q₂=1) (hp₂ : nativeSpinQNorm p₂=1)
    (r₁ : nativeSpinQMatrix q₁=nativeSpinQMatrix p₁)
    (r₂ : nativeSpinQMatrix q₂=nativeSpinQMatrix p₂) :
    actualNativeRelativeSpinSign (nativeSpinQProduct q₁ q₂) (nativeSpinQProduct p₁ p₂)=
      actualNativeRelativeSpinSign q₁ p₁ + actualNativeRelativeSpinSign q₂ p₂ := by
  have a : nativeSpinQNorm (nativeSpinQProduct q₁ q₂)=1 := by
    rw [actual_spin_quaternion_norm_product,hq₁,hq₂,mul_one]
  have b : nativeSpinQNorm (nativeSpinQProduct p₁ p₂)=1 := by
    rw [actual_spin_quaternion_norm_product,hp₁,hp₂,mul_one]
  have r : nativeSpinQMatrix (nativeSpinQProduct q₁ q₂)=nativeSpinQMatrix (nativeSpinQProduct p₁ p₂) := by
    rw [actual_spin_quaternion_real_rotation_composes,actual_spin_quaternion_real_rotation_composes,r₁,r₂]
  apply actual_spin_lift_sign_injective _ b
  calc
    _=nativeSpinQProduct q₁ q₂ := spin_sign_acts_as_comparison a b r
    _=nativeSpinQProduct (actualSpinLiftSign (actualNativeRelativeSpinSign q₁ p₁) p₁)
        (actualSpinLiftSign (actualNativeRelativeSpinSign q₂ p₂) p₂) := by
      rw [spin_sign_acts_as_comparison hq₁ hp₁ r₁,spin_sign_acts_as_comparison hq₂ hp₂ r₂]
    _=_ := actual_spin_lift_sign_product _ _ _ _

theorem actual_native_relative_spin_sign_trans
    {q p r : NativeSpinQuaternion}
    (hq : nativeSpinQNorm q=1) (hp : nativeSpinQNorm p=1) (hr : nativeSpinQNorm r=1)
    (a : nativeSpinQMatrix q=nativeSpinQMatrix p) (b : nativeSpinQMatrix p=nativeSpinQMatrix r) :
    actualNativeRelativeSpinSign q p+actualNativeRelativeSpinSign p r=actualNativeRelativeSpinSign q r := by
  apply (actual_spin_lift_sign_injective r hr)
  calc
    _=actualSpinLiftSign (actualNativeRelativeSpinSign q p)
        (actualSpinLiftSign (actualNativeRelativeSpinSign p r) r) :=
      (actual_spin_lift_sign_add _ _ _).symm
    _=q := by rw [spin_sign_acts_as_comparison hp hr b,spin_sign_acts_as_comparison hq hp a]
    _=_ := (spin_sign_acts_as_comparison hq hr (a.trans b)).symm

def actualNativeSingularQuaternionEdgeCharge
    (L : C(NativeSimplex 1,NativeSpinQuaternion)) (a b : NativeSpinQuaternion) : ZMod 2 :=
  actualNativeRelativeSpinSign (L (StdSimplex.single 0)) a+
    actualNativeRelativeSpinSign (L (StdSimplex.single 1)) b

private theorem actual_native_lift_constant_signed_continuous
    {X : Type*} [TopologicalSpace X] (d : ZMod 2) (L : C(X,NativeSpinQuaternion)) :
    Continuous (fun x=>actualSpinLiftSign d (L x)) := by
  by_cases H : d=0
  · simpa only [actualSpinLiftSign,H,ite_true] using L.continuous
  · simp only [actualSpinLiftSign,H,ite_false]
    change Continuous (-(L : X→NativeSpinQuaternion))
    exact L.continuous.neg

theorem actual_native_edge_charge_is_independent_of_the_lift_of_its_own_true_rotation
    (R : C(NativeSimplex 1,SpinRealMatrix)) (L G : C(NativeSimplex 1,NativeSpinQuaternion))
    (l : ∀x,nativeSpinQNorm (L x)=1 ∧ nativeSpinQMatrix (L x)=R x)
    (g : ∀x,nativeSpinQNorm (G x)=1 ∧ nativeSpinQMatrix (G x)=R x)
    (a b : NativeSpinQuaternion) (an : nativeSpinQNorm a=1) (bn : nativeSpinQNorm b=1)
    (ar : nativeSpinQMatrix a=R (StdSimplex.single 0))
    (br : nativeSpinQMatrix b=R (StdSimplex.single 1)) :
    actualNativeSingularQuaternionEdgeCharge L a b=actualNativeSingularQuaternionEdgeCharge G a b := by
  let x₀ : NativeSimplex 1 := StdSimplex.single 0
  let d := actualNativeRelativeSpinSign (L x₀) (G x₀)
  let G' : C(NativeSimplex 1,NativeSpinQuaternion) :=
    ⟨fun x=>actualSpinLiftSign d (G x),actual_native_lift_constant_signed_continuous d G⟩
  have SO (x : NativeSimplex 1) : (R x).transpose*R x=1 ∧ (R x).det=1 := by
    rw [←(l x).2,actual_c30r_spin_quaternion_matrix_real_frame,actual_c30r_spin_quaternion_matrix_det,
      (l x).1,one_pow,one_pow,one_smul]
    exact ⟨rfl,rfl⟩
  obtain ⟨P,_,uniq⟩ := actual_rotation_of_a_genuine_singular_simplex_lifts_uniquely_with_its_original_value
    1 R SO x₀ (L x₀) (l x₀).1 (l x₀).2
  have data (x) : nativeSpinQNorm (G' x)=1 ∧ nativeSpinQMatrix (G' x)=R x := by
    have h := actual_spin_lift_sign_preserves_physical_matrix d (G x)
    exact ⟨h.1.trans (g x).1,h.2.trans (g x).2⟩
  have first : G' x₀=L x₀ := spin_sign_acts_as_comparison (l x₀).1 (g x₀).1
    ((l x₀).2.trans (g x₀).2.symm)
  have eq : L=G' := (uniq L ⟨l,rfl⟩).trans (uniq G' ⟨data,first⟩).symm
  rw [eq]
  change actualNativeRelativeSpinSign (actualSpinLiftSign d (G (StdSimplex.single 0))) a+
      actualNativeRelativeSpinSign (actualSpinLiftSign d (G (StdSimplex.single 1))) b=
    actualNativeRelativeSpinSign (G (StdSimplex.single 0)) a+
      actualNativeRelativeSpinSign (G (StdSimplex.single 1)) b
  rw [actual_native_relative_spin_sign_under_a_signed_quaternion (g _).1 an ( (g _).2.trans ar.symm),
    actual_native_relative_spin_sign_under_a_signed_quaternion (g _).1 bn ( (g _).2.trans br.symm)]
  have dd : d+d=0 := by
    rcases actual_mod_two_zero_or_one d with a|a
    · rw [a,zero_add]
    · rw [a]; decide
  calc
    _=d+d+(actualNativeRelativeSpinSign (G (StdSimplex.single 0)) a+
        actualNativeRelativeSpinSign (G (StdSimplex.single 1)) b) := by ac_rfl
    _=_ := by rw [dd,zero_add]

theorem same_original_edge_degree_changes_only_by_the_true_vertex_endpoint_coboundary
    (L : C(NativeSimplex 1,NativeSpinQuaternion))
    (a a' b b' : NativeSpinQuaternion)
    (la : nativeSpinQNorm (L (StdSimplex.single 0))=1)
    (lb : nativeSpinQNorm (L (StdSimplex.single 1))=1)
    (an : nativeSpinQNorm a=1) (an' : nativeSpinQNorm a'=1)
    (bn : nativeSpinQNorm b=1) (bn' : nativeSpinQNorm b'=1)
    (ar : nativeSpinQMatrix (L (StdSimplex.single 0))=nativeSpinQMatrix a)
    (br : nativeSpinQMatrix (L (StdSimplex.single 1))=nativeSpinQMatrix b)
    (ar' : nativeSpinQMatrix a=nativeSpinQMatrix a')
    (br' : nativeSpinQMatrix b=nativeSpinQMatrix b') :
    actualNativeSingularQuaternionEdgeCharge L a' b'=
      actualNativeSingularQuaternionEdgeCharge L a b+
        (actualNativeRelativeSpinSign a a'+actualNativeRelativeSpinSign b b') := by
  unfold actualNativeSingularQuaternionEdgeCharge
  rw [←actual_native_relative_spin_sign_trans la an an' ar ar',
    ←actual_native_relative_spin_sign_trans lb bn bn' br br']
  ac_rfl

#print axioms one_actual_oriented_physical_rotation_has_a_unit_quaternion
#print axioms actual_native_relative_spin_sign_of_the_same_two_quaternion_products
#print axioms actual_native_edge_charge_is_independent_of_the_lift_of_its_own_true_rotation
#print axioms same_original_edge_degree_changes_only_by_the_true_vertex_endpoint_coboundary
end
end EMClassification.Tod3.SpinClifford
