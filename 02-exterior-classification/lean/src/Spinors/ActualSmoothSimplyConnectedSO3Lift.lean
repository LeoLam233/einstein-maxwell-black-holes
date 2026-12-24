import integration_tod3.SpinActualBranchCoverLifting
import integration_tod3.SpinActualNativeEveryOrientedOverlap
import Mathlib.Analysis.Convex.PathConnected

/-! A real SO(3) field admits one lift throughout any simply
connected Euclidean overlap. The covering data here come from the
four actual smooth Cayley branches of that very field. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Tod4 PairedGeometry
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4700000

theorem actual_spin_SO3_field_lifts_on_one_simply_connected_open
    (U : TopologicalSpace.Opens SpaceModel) [SimplyConnectedSpace U] (b : U)
    (R : SpaceModel→SpinRealMatrix)
    (smooth : ∀ i j,ContDiffOn ℝ ∞ (fun y=>R y i j) U)
    (SO : ∀ x∈(U : Set SpaceModel),(R x).transpose*R x=1 ∧ (R x).det=1) :
    ∃ q : U→NativeSpinQuaternion,
      (∀ x,nativeSpinQNorm (q x)=1 ∧ nativeSpinQMatrix (q x)=R x.val) ∧
      ∀ x : U,∃ f : SpaceModel→NativeSpinQuaternion,
        ContDiffAt ℝ ∞ (fun y=>(f y).1) x.val ∧
        (∀ i,ContDiffAt ℝ ∞ (fun y=>(f y).2 i) x.val) ∧
        q=ᶠ[𝓝 x](fun y : U=>f y.val) := by
  let D := actualSpinCoverDiagonal
  let c := actualSpinCoverCenter
  let T := fun k y=>D k*R y
  let W := fun k=>{y : SpaceModel|y∈(U : Set SpaceModel) ∧ (T k y+1).det≠0}
  let l := fun k y=>nativeSpinQProduct (c k) (actualSpinCayleyLift (actualSpinCayleyReadAxis (T k y)))
  have Top (k : Fin 4) (y : SpaceModel) (hy : y∈(U : Set SpaceModel)) :
      ∀ i j,ContDiffAt ℝ ∞ (fun z=>T k z i j) y :=
    actual_spin_real_matrix_product_smooth (fun _=>D k) R y (fun _ _=>contDiffAt_const)
      (fun i j=>(smooth i j y hy).contDiffAt (U.isOpen.mem_nhds hy))
  have detC (k : Fin 4) : ContinuousOn (fun y=>(T k y+1).det) U := by
    intro y hy
    have H := actual_spin_real_matrix_det_smooth (fun y=> T k y+1) y (fun i j=>by
      change ContDiffAt ℝ ∞ (fun y=>T k y i j+(1:SpinRealMatrix) i j) y
      exact (Top k y hy i j).add contDiffAt_const)
    exact H.continuousAt.continuousWithinAt
  have Wo (k : Fin 4) : IsOpen (W k) :=
    (detC k).isOpen_inter_preimage U.isOpen (isClosed_singleton (x:=(0:ℝ))).isOpen_compl
  have mem (y : U) : ∃ k,y.val∈W k := by
    obtain ⟨k,K⟩ := actual_spin_any_oriented_frame_has_Cayley_patch (R y.val)
      (SO y.val y.property).1 (SO y.val y.property).2
    exact ⟨k,y.property,K.ne_zero⟩
  choose k km using mem
  have jet (j : Fin 4) (y : SpaceModel) (hy : y∈W j) :
      ContDiffAt ℝ ∞ (fun w=>(l j w).1) y ∧
      (∀ i,ContDiffAt ℝ ∞ (fun w=>(l j w).2 i) y) := by
    have rd := actual_spin_Cayley_family_lift_smooth (T j) y (Top j y hy.1)
      (isUnit_iff_ne_zero.mpr hy.2)
    exact actual_spin_quaternion_left_product_smooth (c j)
      (fun w=>actualSpinCayleyLift (actualSpinCayleyReadAxis (T j w))) y rd.1 rd.2
  have val (j : Fin 4) (y : SpaceModel) (hy : y∈W j) :
      nativeSpinQNorm (l j y)=1 ∧ nativeSpinQMatrix (l j y)=R y := by
    have center := actual_spin_Cayley_centers_are_real_lifts j
    have ortho : (D j).transpose*D j=1 := by
      rw [show D j=nativeSpinQMatrix (c j) from center.2.symm,
        actual_c30r_spin_quaternion_matrix_real_frame,center.1,one_pow,one_smul]
    have sym : (D j).transpose=D j := Matrix.diagonal_transpose _
    have Id : D j*D j=1 := by simpa only [sym] using ortho
    have orth : (T j y).transpose*(T j y)=1 := by
      unfold T
      calc
        _=(R y).transpose*((D j).transpose*D j)*R y := by
          rw [Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
        _=_ := by rw [ortho,Matrix.mul_one,(SO y hy.1).1]
    obtain ⟨N,M⟩ := actual_spin_Cayley_read_true_physical_overlap (T j y) orth
      (isUnit_iff_ne_zero.mpr hy.2)
    change nativeSpinQNorm (nativeSpinQProduct (c j) (actualSpinCayleyLift (actualSpinCayleyReadAxis (T j y))))=1 ∧
      nativeSpinQMatrix (nativeSpinQProduct (c j) (actualSpinCayleyLift (actualSpinCayleyReadAxis (T j y))))=R y
    refine ⟨?_,?_⟩
    · rw [actual_spin_quaternion_norm_product,center.1,N,one_mul]
    · rw [actual_spin_quaternion_real_rotation_composes,center.2,M]
      change D j*(D j*R y)=R y
      rw [←Matrix.mul_assoc,Id,Matrix.one_mul]
  let A : ActualLocalQuaternionRotationLiftCover U (fun x=>R x.val) := {
    U := fun x=>Subtype.val ⁻¹' W (k x)
    openU := fun x=>(Wo (k x)).preimage continuous_subtype_val
    own := km
    L := fun x y=>l (k x) y.val
    continuous := by
      intro x y hy
      obtain ⟨a,d⟩ := jet (k x) y.val hy
      have K : ContinuousAt (fun w=>(l (k x) w).2) y.val :=
        continuousAt_pi.mpr (fun i=>(d i).continuousAt)
      have H : ContinuousAt (l (k x)) y.val := a.continuousAt.prodMk K
      exact (H.comp continuous_subtype_val.continuousAt).continuousWithinAt
    reads := fun x y hy=>val (k x) y.val hy }
  let _ : LocallyPathConnectedSpace SpaceModel :=
    LocallyPathConnectedSpace.of_bases (fun _=>Metric.nhds_basis_ball)
      (fun x e h=>(convex_ball x e).isPathConnected ⟨x,Metric.mem_ball_self h⟩)
  let _ : LocallyPathConnectedSpace U := U.isOpen.locallyPathConnectedSpace
  obtain ⟨q,qv,qg⟩ := A.one_lift_on_same_simply_connected_overlap b
  refine ⟨q,qv,?_⟩
  intro x
  obtain ⟨a,h⟩ := qg x x (A.own x)
  obtain ⟨d₀,d₁⟩ := jet (k x) x.val (km x)
  refine ⟨fun w=>actualSpinLiftSign a (l (k x) w),?_,?_,h⟩
  · by_cases e : a=0
    · simpa [actualSpinLiftSign,e] using d₀
    · simpa [actualSpinLiftSign,e] using d₀.neg
  · intro i
    by_cases e : a=0
    · simpa [actualSpinLiftSign,e] using d₁ i
    · simpa [actualSpinLiftSign,e] using (d₁ i).neg

#print axioms actual_spin_SO3_field_lifts_on_one_simply_connected_open
end
end EMClassification.Tod3.SpinClifford
