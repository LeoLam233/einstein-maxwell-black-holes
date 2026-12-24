import C30RSeatSpin.OriginalTruncatedCoreModTwoOrdinaryPairChain
import integration_tod3.SpinActualSmoothSimplyConnectedSO3Lift
import integration_tod3.SpinActualRelativeCycleFromTrueCover
import Mathlib.Analysis.Convex.Contractible

/-! The actual four Cayley branches lift a continuous physical SO(3)
rotation on each true ordinary singular simplex, with the original value
at any one specified vertex or point. This removes a differentiability or
whole-image-in-one-chart requirement on the singular paths/triangles that
test the physical spin obstruction. It is not a global spin structure on a
variable physical frame bundle. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Convexity Tod4 PairedGeometry SpinObstruction
open EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

private abbrev Entries := Ix3×Ix3→ℝ
private def asMatrix (a : Entries) : SpinRealMatrix := fun i j=>a (i,j)

private def rotatedMatrix (k : Fin 4) (a : Entries) : SpinRealMatrix :=
  actualSpinCoverDiagonal k * asMatrix a

private theorem rotatedMatrix_smooth (k : Fin 4) (x : Entries) (i j : Ix3) :
    ContDiffAt ℝ ∞ (fun y=>rotatedMatrix k y i j) x :=
  actual_spin_real_matrix_product_smooth (fun _=>actualSpinCoverDiagonal k) asMatrix x
    (fun _ _=>contDiffAt_const) (fun i j=>by
      have z : ContDiff ℝ ∞ (fun y : Entries=>y (i,j)) := by fun_prop
      exact z.contDiffAt) i j

private def originalBranch (k : Fin 4) (a : Entries) : NativeSpinQuaternion :=
  nativeSpinQProduct (actualSpinCoverCenter k)
    (actualSpinCayleyLift (actualSpinCayleyReadAxis (rotatedMatrix k a)))

private theorem originalBranch_continuous_at (k : Fin 4) (x : Entries)
    (good : (rotatedMatrix k x+1).det≠0) : ContinuousAt (originalBranch k) x := by
  have rd := actual_spin_Cayley_family_lift_smooth (rotatedMatrix k) x
    (rotatedMatrix_smooth k x) (isUnit_iff_ne_zero.mpr good)
  have jets := actual_spin_quaternion_left_product_smooth (actualSpinCoverCenter k)
    (fun w=>actualSpinCayleyLift (actualSpinCayleyReadAxis (rotatedMatrix k w))) x rd.1 rd.2
  exact jets.1.continuousAt.prodMk (continuousAt_pi.mpr (fun j=>(jets.2 j).continuousAt))

private theorem originalBranch_reads_the_same (k : Fin 4) (a : Entries)
    (ortho : (asMatrix a).transpose * asMatrix a = 1)
    (good : (rotatedMatrix k a+1).det≠0) :
    nativeSpinQNorm (originalBranch k a)=1 ∧ nativeSpinQMatrix (originalBranch k a)=asMatrix a := by
  let D := actualSpinCoverDiagonal k
  let c := actualSpinCoverCenter k
  let T := rotatedMatrix k a
  have center := actual_spin_Cayley_centers_are_real_lifts k
  have dt : D.transpose*D=1 := by
    rw [show D=nativeSpinQMatrix c from center.2.symm,
      actual_c30r_spin_quaternion_matrix_real_frame,center.1,one_pow,one_smul]
  have sym : D.transpose=D := Matrix.diagonal_transpose _
  have idD : D*D=1 := by simpa only [sym] using dt
  have tO : T.transpose*T=1 := by
    change (D * asMatrix a).transpose*(D * asMatrix a)=1
    calc
      _ = (asMatrix a).transpose*(D.transpose*D)*(asMatrix a) := by
        rw [Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
      _ = 1 := by rw [dt, Matrix.mul_one,ortho]
  obtain ⟨hn,hR⟩ := actual_spin_Cayley_read_true_physical_overlap T tO (isUnit_iff_ne_zero.mpr good)
  change nativeSpinQNorm (nativeSpinQProduct c (actualSpinCayleyLift (actualSpinCayleyReadAxis T)))=1 ∧
    nativeSpinQMatrix (nativeSpinQProduct c (actualSpinCayleyLift (actualSpinCayleyReadAxis T)))=asMatrix a
  refine ⟨?_,?_⟩
  · rw [actual_spin_quaternion_norm_product,center.1,hn,one_mul]
  · rw [actual_spin_quaternion_real_rotation_composes,center.2,hR]
    change D*(D*asMatrix a)=asMatrix a
    rw [←Matrix.mul_assoc,idD,Matrix.one_mul]

variable {X : Type*} [TopologicalSpace X]

private theorem signed_lift_cont (d : ZMod 2) (a : X→NativeSpinQuaternion) (x : X)
    (h : ContinuousAt a x) : ContinuousAt (fun y=>actualSpinLiftSign d (a y)) x := by
  by_cases e : d=0
  · simpa only [actualSpinLiftSign,e,ite_true] using h
  · simp only [actualSpinLiftSign,e,ite_false]
    change ContinuousAt (-a) x
    exact h.neg

/-- The continuous rotation of a real frame lifts uniquely after setting
one true quaternion on a simply connected parameter space. -/
theorem actual_continuous_original_SO3_rotation_has_one_lift_with_its_prescribed_real_quaternion
    [LocallyPathConnectedSpace X] [SimplyConnectedSpace X]
    (R : C(X,SpinRealMatrix))
    (inSO : ∀ x,(R x).transpose*R x=1 ∧ (R x).det=1)
    (x₀ : X) (q₀ : NativeSpinQuaternion)
    (qN : nativeSpinQNorm q₀=1) (qR : nativeSpinQMatrix q₀=R x₀) :
    ∃! L : C(X,NativeSpinQuaternion),
      (∀x,nativeSpinQNorm (L x)=1 ∧ nativeSpinQMatrix (L x)=R x) ∧ L x₀=q₀ := by
  classical
  let r : X→Entries := fun x p=>R x p.1 p.2
  have rc : Continuous r := continuous_pi (fun p=>
    (continuous_apply p.2).comp ((continuous_apply p.1).comp R.continuous))
  let W : Fin 4→Set X := fun k=>{x | (rotatedMatrix k (r x)+1).det≠0}
  have Wo (k : Fin 4) : IsOpen (W k) := by
    have c : Continuous (fun a : Entries=>(rotatedMatrix k a+1).det) := by
      apply continuous_iff_continuousAt.mpr
      intro a
      have d : ContDiffAt ℝ ∞ (fun c : Entries=>(rotatedMatrix k c+1).det) a := by
        apply actual_spin_real_matrix_det_smooth
        intro i j
        exact (rotatedMatrix_smooth k a i j).add contDiffAt_const
      exact d.continuousAt
    exact isClosed_singleton.isOpen_compl.preimage (c.comp rc)
  have mem (x : X) : ∃ k,x∈W k := by
    obtain ⟨k,hk⟩ := actual_spin_any_oriented_frame_has_Cayley_patch (R x) (inSO x).1 (inSO x).2
    exact ⟨k,hk.ne_zero⟩
  choose k h using mem
  let A : ActualLocalQuaternionRotationLiftCover X R := {
    U := fun x=>W (k x)
    openU := fun x=>Wo (k x)
    own := h
    L := fun x y=>originalBranch (k x) (r y)
    continuous := by
      intro x y hy
      exact ((originalBranch_continuous_at (k x) _ hy).comp rc.continuousAt).continuousWithinAt
    reads := fun x y hy=>originalBranch_reads_the_same (k x) (r y) (inSO y).1 hy }
  obtain ⟨L,hL,loc⟩ := A.one_lift_on_same_simply_connected_overlap x₀
  have Lc : Continuous L := by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨d,hd⟩ := loc x x (A.own x)
    have c₀ := (A.continuous x x (A.own x)).continuousAt ((A.openU x).mem_nhds (A.own x))
    have c := signed_lift_cont d (A.L x) x c₀
    have vv := hd.self_of_nhds
    have t := c.tendsto.congr' hd.symm
    change Tendsto L (𝓝 x) (𝓝 (L x))
    rw [vv]
    exact t
  let d := actualNativeRelativeSpinSign q₀ (L x₀)
  let Q : C(X,NativeSpinQuaternion) :=
    ⟨fun x=>actualSpinLiftSign d (L x),
      continuous_iff_continuousAt.mpr (fun x=>signed_lift_cont d L x Lc.continuousAt)⟩
  have reads (x : X) : nativeSpinQNorm (Q x)=1 ∧ nativeSpinQMatrix (Q x)=R x := by
    obtain ⟨a,b⟩ := actual_spin_lift_sign_preserves_physical_matrix d (L x)
    exact ⟨a.trans (hL x).1,b.trans (hL x).2⟩
  have q : Q x₀=q₀ := (actual_native_relative_spin_sign_reads q₀ (L x₀) qN (hL x₀).1
    (qR.trans (hL x₀).2.symm)).2
  refine ⟨Q,⟨reads,q⟩,?_⟩
  intro G g
  let f : X→ZMod 2 := fun x=>actualNativeRelativeSpinSign (G x) (Q x)
  have fc (x : X) : f=ᶠ[𝓝 x](fun _=>f x) := by
    apply actual_native_relative_spin_sign_locally_constant G Q x
      (actual_quaternion_pair_continuous_at G Q x G.continuous.continuousAt Q.continuous.continuousAt)
    exact Filter.Eventually.of_forall (fun y=>⟨(g.1 y).1,(reads y).1,(g.1 y).2.trans (reads y).2.symm⟩)
  have f₀ : f x₀=0 := by
    apply actual_spin_lift_sign_injective _ (reads x₀).1
    have eq := (actual_native_relative_spin_sign_reads (G x₀) (Q x₀) (g.1 x₀).1 (reads x₀).1
      ((g.1 x₀).2.trans (reads x₀).2.symm)).2
    change actualSpinLiftSign (f x₀) (Q x₀)=G x₀ at eq
    change actualSpinLiftSign (f x₀) (Q x₀)=actualSpinLiftSign (0:ZMod 2) (Q x₀)
    exact eq.trans (g.2.trans (q.symm.trans (by simp [actualSpinLiftSign])))
  apply ContinuousMap.ext
  intro y
  have eq := (actual_native_relative_spin_sign_reads (G y) (Q y) (g.1 y).1 (reads y).1
    ((g.1 y).2.trans (reads y).2.symm)).2
  change actualSpinLiftSign (f y) (Q y)=G y at eq
  rw [actual_discrete_charge_constant_on_true_connected_patch Set.univ f (fun x _=>fc x)
    isPreconnected_univ (Set.mem_univ y) (Set.mem_univ x₀),f₀] at eq
  simpa [actualSpinLiftSign] using eq.symm

private def probabilityCoordinates (n : ℕ) : Set (Fin (n+1)→ℝ) :=
  {x | (∀ i,0≤x i) ∧ ∑ i,x i=1}

private def genuineSimplexHomeo (n : ℕ) : NativeSimplex n ≃ₜ probabilityCoordinates n := by
  classical
  let g : NativeSimplex n→probabilityCoordinates n :=
    fun x=>⟨x.weights,x.weights_nonneg,x.total_of_fintype⟩
  let f : probabilityCoordinates n→NativeSimplex n :=
    fun x=>by
      let v : Fin (n+1)→₀ℝ := Finsupp.equivFunOnFinite.symm x.val
      have values (i : Fin (n+1)) : v i=x.val i :=
        congrFun (Finsupp.equivFunOnFinite.apply_symm_apply x.val) i
      exact ⟨v,fun i=>by rw [values]; exact x.property.1 i,by
        rw [Finsupp.sum_fintype _ _ (fun _=>rfl)]
        simpa only [values] using x.property.2⟩
  refine { toFun:=g,invFun:=f,left_inv:=?_,right_inv:=?_,continuous_toFun:=?_,continuous_invFun:=?_ }
  · intro x
    apply StdSimplex.ext
    ext i
    rfl
  · intro x
    apply Subtype.ext
    funext i
    rfl
  · exact (continuous_pi (fun i=>StdSimplex.continuous_weights_apply ℝ i)).subtype_mk _
  · apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n+1))).continuous_iff.mpr
    exact continuous_subtype_val

private theorem probabilityCoordinates_convex (n : ℕ) : Convex ℝ (probabilityCoordinates n) := by
  intro x hx y hy a b ha hb ab
  refine ⟨fun i=>add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)),?_⟩
  change (∑ i : Fin (n+1), (a*x i+b*y i))=1
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,hx.2,hy.2,mul_one,mul_one,ab]

/-- Arbitrary continuous rotations on the honest standard simplex,
including every edge, triangle and tetrahedron of the physical test. -/
theorem actual_rotation_of_a_genuine_singular_simplex_lifts_uniquely_with_its_original_value
    (n : ℕ) (R : C(NativeSimplex n,SpinRealMatrix))
    (inSO : ∀ x,(R x).transpose*R x=1 ∧ (R x).det=1)
    (x₀ : NativeSimplex n) (q₀ : NativeSpinQuaternion)
    (qN : nativeSpinQNorm q₀=1) (qR : nativeSpinQMatrix q₀=R x₀) :
    ∃! L : C(NativeSimplex n,NativeSpinQuaternion),
      (∀x,nativeSpinQNorm (L x)=1 ∧ nativeSpinQMatrix (L x)=R x) ∧ L x₀=q₀ := by
  let e := genuineSimplexHomeo n
  have : LocallyPathConnectedSpace (probabilityCoordinates n) := (probabilityCoordinates_convex n).locallyPathConnectedSpace
  have : LocallyPathConnectedSpace (NativeSimplex n) := e.symm.locallyPathConnectedSpace
  have : ContractibleSpace (probabilityCoordinates n) := (probabilityCoordinates_convex n).contractibleSpace
    ⟨(e x₀).val,(e x₀).property⟩
  have : ContractibleSpace (NativeSimplex n) := e.contractibleSpace
  exact actual_continuous_original_SO3_rotation_has_one_lift_with_its_prescribed_real_quaternion R inSO x₀ q₀ qN qR

#print axioms actual_continuous_original_SO3_rotation_has_one_lift_with_its_prescribed_real_quaternion
#print axioms actual_rotation_of_a_genuine_singular_simplex_lifts_uniquely_with_its_original_value
end
end EMClassification.Tod3.SpinClifford
