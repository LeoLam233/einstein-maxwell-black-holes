import C30RSeatSpin.OriginalPhysicalTrueChartEdgeBookItsExactObstructionAndVertexCorrection

/-! Along a true singular path in a real overlap, the two local edge
comparisons differ by the lift of *the same* physical overlap rotation.
With the two actual vertex corrections, the relative sign with any
continuous local lift is therefore identical at both endpoints. This is
the pointwise algebra needed to make the final global lifts locally
smooth without assuming that the whole chart overlap is connected. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Convexity PairedGeometry
open EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology Matrix
noncomputable section
set_option autoImplicit false

theorem actual_native_relative_spin_sign_after_changing_both_true_unit_lifts
    (q p : NativeSpinQuaternion) (qn : nativeSpinQNorm q=1) (pn : nativeSpinQNorm p=1)
    (same : nativeSpinQMatrix q=nativeSpinQMatrix p) (a b : ZMod 2) :
    actualNativeRelativeSpinSign (actualSpinLiftSign a q) (actualSpinLiftSign b p)=
      a+b+actualNativeRelativeSpinSign q p := by
  let c := actualNativeRelativeSpinSign (actualSpinLiftSign a q) (actualSpinLiftSign b p)
  let d := actualNativeRelativeSpinSign q p
  have Q := actual_spin_lift_sign_preserves_physical_matrix a q
  have P := actual_spin_lift_sign_preserves_physical_matrix b p
  have e := (actual_native_relative_spin_sign_reads _ _ (Q.1.trans qn) (P.1.trans pn)
    (Q.2.trans (same.trans P.2.symm))).2
  change actualSpinLiftSign c (actualSpinLiftSign b p)=actualSpinLiftSign a q at e
  have v := (actual_native_relative_spin_sign_reads q p qn pn same).2
  change actualSpinLiftSign d p=q at v
  have w : c+b=a+d := by
    apply actual_spin_lift_sign_injective p pn
    change actualSpinLiftSign (c+b) p=actualSpinLiftSign (a+d) p
    rw [←actual_spin_lift_sign_add c b p,←actual_spin_lift_sign_add a d p,e,v]
  change c=a+b+d
  calc
    c=c+0 := (add_zero _).symm
    _=c+(b+b) := by rw [actual_native_double_sign_vanishes]
    _=(c+b)+b := (add_assoc _ _ _).symm
    _=a+b+d := by rw [w]; ac_rfl

private theorem continuous_true_edge_lifts_of_one_rotation_have_the_same_endpoint_difference
    (Q L : C(NativeSimplex 1,NativeSpinQuaternion))
    (q : ∀x,nativeSpinQNorm (Q x)=1)
    (l : ∀x,nativeSpinQNorm (L x)=1)
    (eq : ∀x,nativeSpinQMatrix (Q x)=nativeSpinQMatrix (L x)) :
    actualNativeRelativeSpinSign (Q (StdSimplex.single 0)) (L (StdSimplex.single 0))=
      actualNativeRelativeSpinSign (Q (StdSimplex.single 1)) (L (StdSimplex.single 1)) := by
  have c : Continuous (fun x=>actualNativeQuaternionPair (Q x) (L x)) :=
    continuous_iff_continuousAt.mpr (fun x=>actual_quaternion_pair_continuous_at Q L x
      Q.continuous.continuousAt L.continuous.continuousAt)
  exact actual_spin_lift_relative_sign_constant_on_connected_overlap isPreconnected_univ Q L c.continuousOn
    (fun x _=>⟨q x,l x,eq x⟩) (mem_univ _) (mem_univ _)

theorem the_two_true_original_edge_books_measure_the_change_of_their_one_actual_overlap_lift_only_at_their_endpoints
    (P Q L : C(NativeSimplex 1,NativeSpinQuaternion))
    (p : ∀j : NativeSimplex 1,nativeSpinQNorm (P j)=1)
    (qn : ∀j,nativeSpinQNorm (Q j)=1) (ln : ∀j,nativeSpinQNorm (L j)=1)
    (r : ∀j,nativeSpinQMatrix (L j)*nativeSpinQMatrix (P j)=nativeSpinQMatrix (Q j))
    (A B E : Fin 2→NativeSpinQuaternion)
    (an : ∀j,nativeSpinQNorm (A j)=1)
    (bn : ∀j,nativeSpinQNorm (B j)=1)
    (en : ∀j,nativeSpinQNorm (E j)=1)
    (d : ∀j,nativeSpinQMatrix (B j)*nativeSpinQMatrix (L (StdSimplex.single j))=nativeSpinQMatrix (A j))
    (m : ∀j,nativeSpinQMatrix (A j)*nativeSpinQMatrix (P (StdSimplex.single j))=nativeSpinQMatrix (E j)) :
    let a (j : Fin 2) := actualNativeRelativeSpinSign
      (nativeSpinQProduct (A j) (P (StdSimplex.single j))) (E j)
    let b (j : Fin 2) := actualNativeRelativeSpinSign
      (nativeSpinQProduct (B j) (Q (StdSimplex.single j))) (E j)
    let e (j : Fin 2) := actualNativeRelativeSpinSign
      (nativeSpinQProduct (B j) (L (StdSimplex.single j))) (A j)
    (a 0+a 1)+(b 0+b 1)=e 0+e 1 := by
  intro a b e
  let T : C(NativeSimplex 1,NativeSpinQuaternion) :=
    ⟨fun x=>nativeSpinQProduct (L x) (P x),actual_native_quaternion_product_is_continuous_on_its_true_two_fields L P⟩
  have t (x : NativeSimplex 1) : nativeSpinQNorm (T x)=1 ∧ nativeSpinQMatrix (T x)=nativeSpinQMatrix (Q x) := by
    change nativeSpinQNorm (nativeSpinQProduct (L x) (P x))=1 ∧
      nativeSpinQMatrix (nativeSpinQProduct (L x) (P x))=nativeSpinQMatrix (Q x)
    rw [actual_spin_quaternion_norm_product,ln,p,mul_one,actual_spin_quaternion_real_rotation_composes,r]
    exact ⟨rfl,rfl⟩
  let u (j : Fin 2) := actualNativeRelativeSpinSign (Q (StdSimplex.single j)) (T (StdSimplex.single j))
  have uu : u 0=u 1 := continuous_true_edge_lifts_of_one_rotation_have_the_same_endpoint_difference Q T
    qn (fun x=>(t x).1) (fun x=>(t x).2.symm)
  have h (i : Fin 2) : b i=u i+e i+a i := by
    let x : NativeSimplex 1 := StdSimplex.single i
    let q₁ := nativeSpinQProduct (B i) (Q x)
    let q₂ := nativeSpinQProduct (B i) (T x)
    let q₃ := nativeSpinQProduct (A i) (P x)
    have h₁ : nativeSpinQNorm q₁=1 := by
      change nativeSpinQNorm (nativeSpinQProduct (B i) (Q x))=1
      rw [actual_spin_quaternion_norm_product,bn,qn,mul_one]
    have h₂ : nativeSpinQNorm q₂=1 := by
      change nativeSpinQNorm (nativeSpinQProduct (B i) (T x))=1
      rw [actual_spin_quaternion_norm_product,bn,(t x).1,mul_one]
    have h₃ : nativeSpinQNorm q₃=1 := by
      change nativeSpinQNorm (nativeSpinQProduct (A i) (P x))=1
      rw [actual_spin_quaternion_norm_product,an,p,mul_one]
    have eq12 : nativeSpinQMatrix q₁=nativeSpinQMatrix q₂ := by
      change nativeSpinQMatrix (nativeSpinQProduct (B i) (Q x))=nativeSpinQMatrix (nativeSpinQProduct (B i) (T x))
      rw [actual_spin_quaternion_real_rotation_composes,actual_spin_quaternion_real_rotation_composes,(t x).2]
    have ass : q₂=nativeSpinQProduct (nativeSpinQProduct (B i) (L x)) (P x) :=
      (actual_spin_quaternion_product_assoc _ _ _).symm
    have eq23 : nativeSpinQMatrix q₂=nativeSpinQMatrix q₃ := by
      rw [ass]
      change nativeSpinQMatrix (nativeSpinQProduct (nativeSpinQProduct (B i) (L x)) (P x))=
        nativeSpinQMatrix (nativeSpinQProduct (A i) (P x))
      calc
        _=nativeSpinQMatrix (nativeSpinQProduct (B i) (L x))*nativeSpinQMatrix (P x) :=
          actual_spin_quaternion_real_rotation_composes _ _
        _=nativeSpinQMatrix (A i)*nativeSpinQMatrix (P x) := by
          rw [actual_spin_quaternion_real_rotation_composes]
          exact congrArg (fun W : SpinRealMatrix=>W*nativeSpinQMatrix (P x)) (d i)
        _=_ := (actual_spin_quaternion_real_rotation_composes _ _).symm
    have eq3E : nativeSpinQMatrix q₃=nativeSpinQMatrix (E i) := by
      change nativeSpinQMatrix (nativeSpinQProduct (A i) (P x))=nativeSpinQMatrix (E i)
      rw [actual_spin_quaternion_real_rotation_composes]
      exact m i
    have H₁ : actualNativeRelativeSpinSign q₁ q₂=u i := by
      have g := actual_native_relative_spin_sign_of_the_same_two_quaternion_products
        (bn i) (bn i) (qn x) (t x).1 rfl (t x).2.symm
      simpa only [q₁,q₂,u,x,actual_native_relative_spin_sign_self _ (bn i),zero_add] using g
    have H₂ : actualNativeRelativeSpinSign q₂ q₃=e i := by
      have nBL : nativeSpinQNorm (nativeSpinQProduct (B i) (L x))=1 := by
        rw [actual_spin_quaternion_norm_product,bn,ln,mul_one]
      have rBL : nativeSpinQMatrix (nativeSpinQProduct (B i) (L x))=nativeSpinQMatrix (A i) :=
        (actual_spin_quaternion_real_rotation_composes _ _).trans (d i)
      rw [ass]
      have g := actual_native_relative_spin_sign_of_the_same_two_quaternion_products
        nBL (an i) (p x) (p x) rBL rfl
      simpa only [q₃,e,x,actual_native_relative_spin_sign_self _ (p x),add_zero] using g
    change actualNativeRelativeSpinSign q₁ (E i)=u i+e i+actualNativeRelativeSpinSign q₃ (E i)
    rw [←H₁,←H₂,actual_native_relative_spin_sign_trans h₁ h₂ h₃ eq12 eq23,
      actual_native_relative_spin_sign_trans h₁ h₃ (en i) (eq12.trans eq23) eq3E]
  rw [h 0,h 1,←uu]
  calc
    _=(u 0+u 0)+(a 0+a 0)+(a 1+a 1)+(e 0+e 1) := by ac_rfl
    _=_ := by simp only [actual_native_double_sign_vanishes,zero_add]

theorem two_original_vertex_corrections_make_the_relative_overlap_sign_identical_at_the_two_true_endpoints
    (a p₀ p₁ q₀ q₁ e₀ e₁ u₀ u₁ v₀ v₁ : ZMod 2)
    (localCost : (p₀+p₁)+(q₀+q₁)=e₀+e₁)
    (left : a+p₀+p₁=u₁+u₀)
    (right : a+q₀+q₁=v₁+v₀) :
    v₀+u₀+e₀=v₁+u₁+e₁ := by
  have t : (u₁+u₀)+(v₁+v₀)=e₀+e₁ := by
    rw [←left,←right]
    calc
      _=(a+a)+((p₀+p₁)+(q₀+q₁)) := by ac_rfl
      _=_ := by rw [actual_native_double_sign_vanishes,zero_add,localCost]
  have h : (v₀+u₀+e₀)+(v₁+u₁+e₁)=0 := by
    calc
      _=((u₁+u₀)+(v₁+v₀))+(e₀+e₁) := by ac_rfl
      _=0 := by rw [t,actual_native_double_sign_vanishes]
  calc
    _=(v₀+u₀+e₀)+0 := (add_zero _).symm
    _=(v₀+u₀+e₀)+((v₁+u₁+e₁)+(v₁+u₁+e₁)) := by rw [actual_native_double_sign_vanishes]
    _=((v₀+u₀+e₀)+(v₁+u₁+e₁))+(v₁+u₁+e₁) := (add_assoc _ _ _).symm
    _=_ := by rw [h,zero_add]

#print axioms the_two_true_original_edge_books_measure_the_change_of_their_one_actual_overlap_lift_only_at_their_endpoints
#print axioms two_original_vertex_corrections_make_the_relative_overlap_sign_identical_at_the_two_true_endpoints
end
end EMClassification.Tod3.SpinClifford
