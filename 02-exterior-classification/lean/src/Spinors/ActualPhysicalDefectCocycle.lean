import integration_tod3.SpinActualPhysicalTransitionChain

/-! The true local spin obstruction is an additive mod-two cocycle:
on four genuine physical chart overlaps, associativity of the actual
quaternion action gives the exact sign law. Changing overlap signs
changes this by the actual coboundary, with the metric unchanged. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Tod4 PairedGeometry
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

theorem actual_spin_quaternion_product_assoc (q p s : NativeSpinQuaternion) :
    nativeSpinQProduct (nativeSpinQProduct q p) s=nativeSpinQProduct q (nativeSpinQProduct p s) := by
  have H : nativeSpinQAction (nativeSpinQProduct (nativeSpinQProduct q p) s) nativeSpinReference=
       nativeSpinQAction (nativeSpinQProduct q (nativeSpinQProduct p s)) nativeSpinReference := by
    simp only [←actual_c30r_spin_quaternion_compose]
  simpa only [actual_native_spin_quaternion_reads_reference] using congrArg actualNativeQuaternionOfSpin H

theorem actual_spin_quaternion_product_neg_left (q p : NativeSpinQuaternion) :
    nativeSpinQProduct (-q) p= -nativeSpinQProduct q p := by
  apply Prod.ext
  · simp only [nativeSpinQProduct]
    spin_components
  · funext i
    fin_cases i <;> simp only [nativeSpinQProduct,cross3] <;> spin_components

theorem actual_spin_quaternion_product_neg_right (q p : NativeSpinQuaternion) :
    nativeSpinQProduct q (-p)= -nativeSpinQProduct q p := by
  apply Prod.ext
  · simp only [nativeSpinQProduct]
    spin_components
  · funext i
    fin_cases i <;> simp only [nativeSpinQProduct,cross3] <;> spin_components

def actualSpinLiftSign (c : ZMod 2) (q : NativeSpinQuaternion) : NativeSpinQuaternion :=
  if c=0 then q else -q

theorem actual_mod_two_zero_or_one : ∀ c : ZMod 2,c=0 ∨ c=1 := by decide

theorem actual_spin_lift_sign_add (b c : ZMod 2) (q : NativeSpinQuaternion) :
    actualSpinLiftSign b (actualSpinLiftSign c q)=actualSpinLiftSign (b+c) q := by
  have h : (1:ZMod 2)+1=0 := by decide
  rcases actual_mod_two_zero_or_one b with rfl|rfl <;>
    rcases actual_mod_two_zero_or_one c with rfl|rfl <;> simp [actualSpinLiftSign,h]

theorem actual_spin_lift_sign_product (b c : ZMod 2) (q p : NativeSpinQuaternion) :
    nativeSpinQProduct (actualSpinLiftSign b q) (actualSpinLiftSign c p)=
      actualSpinLiftSign (b+c) (nativeSpinQProduct q p) := by
  have h : (1:ZMod 2)+1=0 := by decide
  rcases actual_mod_two_zero_or_one b with rfl|rfl <;>
    rcases actual_mod_two_zero_or_one c with rfl|rfl <;>
    simp [actualSpinLiftSign,h,actual_spin_quaternion_product_neg_left,actual_spin_quaternion_product_neg_right]

theorem actual_spin_lift_sign_injective (q : NativeSpinQuaternion)
    (norm : nativeSpinQNorm q=1) :
    Injective (fun b : ZMod 2=>actualSpinLiftSign b q) := by
  have nz : q≠ -q := by
    intro h
    have x := congrArg Prod.fst h
    change q.1= -q.1 at x
    have a : q.1=0 := by linarith only [x]
    have b : q.2=0 := by
      funext i
      have e := congrArg (fun s : NativeSpinQuaternion=>s.2 i) h
      change q.2 i= -q.2 i at e
      change q.2 i=0
      linarith only [e]
    have q0 : q=0 := Prod.ext a b
    rw [q0] at norm
    have t : nativeSpinQNorm (0:NativeSpinQuaternion)=0 := by norm_num [nativeSpinQNorm,dot]
    rw [t] at norm
    exact zero_ne_one norm
  intro b c h
  rcases actual_mod_two_zero_or_one b with rfl|rfl <;>
    rcases actual_mod_two_zero_or_one c with rfl|rfl
  · rfl
  · exfalso
    exact nz (by simpa [actualSpinLiftSign] using h)
  · exfalso
    exact nz (by simpa [actualSpinLiftSign] using h.symm)
  · rfl

theorem actual_native_three_lift_defect_cocycle
    (a b c d e f : NativeSpinQuaternion) (N : nativeSpinQNorm f=1)
    (i j k l : ZMod 2)
    (I : nativeSpinQProduct b a=actualSpinLiftSign i d)
    (J : nativeSpinQProduct c d=actualSpinLiftSign j f)
    (K : nativeSpinQProduct c b=actualSpinLiftSign k e)
    (L : nativeSpinQProduct e a=actualSpinLiftSign l f) :
    i+j=k+l := by
  apply actual_spin_lift_sign_injective f N
  calc
    actualSpinLiftSign (i+j) f=actualSpinLiftSign i (actualSpinLiftSign j f) :=
      (actual_spin_lift_sign_add i j f).symm
    _=actualSpinLiftSign i (nativeSpinQProduct c d) := by rw [J]
    _=nativeSpinQProduct c (actualSpinLiftSign i d) := by
      simpa only [actualSpinLiftSign,ite_true,zero_add] using
        (actual_spin_lift_sign_product 0 i c d).symm
    _=nativeSpinQProduct c (nativeSpinQProduct b a) := by rw [I]
    _=nativeSpinQProduct (nativeSpinQProduct c b) a := (actual_spin_quaternion_product_assoc c b a).symm
    _=nativeSpinQProduct (actualSpinLiftSign k e) a := by rw [K]
    _=actualSpinLiftSign k (nativeSpinQProduct e a) := by
      simpa only [actualSpinLiftSign,ite_true,add_zero] using
        actual_spin_lift_sign_product k 0 e a
    _=actualSpinLiftSign k (actualSpinLiftSign l f) := by rw [L]
    _=actualSpinLiftSign (k+l) f := actual_spin_lift_sign_add k l f

theorem actual_spin_defect_changes_by_real_coboundary
    (a b c : NativeSpinQuaternion) (i j k l : ZMod 2)
    (H : nativeSpinQProduct b a=actualSpinLiftSign i c) :
    nativeSpinQProduct (actualSpinLiftSign k b) (actualSpinLiftSign j a)=
      actualSpinLiftSign (k+j+i+l) (actualSpinLiftSign l c) := by
  have ll : l+l=0 := by
    rcases actual_mod_two_zero_or_one l with rfl|rfl
    · exact zero_add 0
    · decide
  rw [actual_spin_lift_sign_product,H,actual_spin_lift_sign_add,actual_spin_lift_sign_add,
    add_assoc (k+j+i),ll,add_zero]

#print axioms actual_spin_quaternion_product_assoc
#print axioms actual_native_three_lift_defect_cocycle
#print axioms actual_spin_defect_changes_by_real_coboundary
end
end EMClassification.Tod3.SpinClifford
