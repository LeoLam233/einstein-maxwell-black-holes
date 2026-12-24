import C30RSeatSpin.OriginalPhysicalTheSameLocalBoundarySpinCocycleErasesTheNativeSingularObstructionOnItsOwnActualCompactCutBoundaryR2
import C30RSeatSpin.OriginalPhysicalTheSameMeasuredSmoothAngularSphereProducesItsOwnContinuousStableSpinCocycleInTheActualTangentCharts

/-! The stable line is the actual metric normal of the two tangent
columns in the old physical coframe. A rotation preserving the
chosen hand and both tangent columns necessarily preserves this
normal as well. The same angular quaternion is therefore an actual
comparison of local stable frames in the old cut atlas. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Topology PairedGeometry Tod4 RestHarmonic
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false

def actualOriginalStableBoundaryTriad (u v : Tangent) : SpinRealMatrix :=
  fun i j=>(![cross3 u v,u,v] : Ix3→Tangent) j i

theorem the_actual_boundary_normal_and_the_two_genuine_orthonormal_angular_columns_make_the_original_positive_stable_triad
    (u v : Tangent) (uu : dot u u=1) (vv : dot v v=1) (uv : dot u v=0) :
    let B := actualOriginalStableBoundaryTriad u v
    B.transpose*B=1 ∧ B.det=1 := by
  let n := cross3 u v
  have vu : dot v u=0 := by
    simpa [dot,mul_comm] using uv
  have nu : dot n u=0 := by simp [n,cross3,dot,Matrix.vecHead,Matrix.vecTail] <;> ring
  have un : dot u n=0 := by simp [n,cross3,dot,Matrix.vecHead,Matrix.vecTail] <;> ring
  have nv : dot n v=0 := by simp [n,cross3,dot,Matrix.vecHead,Matrix.vecTail] <;> ring
  have vn : dot v n=0 := by simp [n,cross3,dot,Matrix.vecHead,Matrix.vecTail] <;> ring
  have nn : dot n n=1 := by
    calc
      _=dot u u*dot v v-(dot u v)^2 := by simp [n,cross3,dot,Matrix.vecHead,Matrix.vecTail] <;> ring
      _=_ := by rw [uu,vv,uv]; norm_num
  let B := actualOriginalStableBoundaryTriad u v
  have e (i j : Ix3) : (B.transpose*B) i j =
      dot ((![n,u,v] : Ix3→Tangent) i) ((![n,u,v] : Ix3→Tangent) j) := by
    simp [B,actualOriginalStableBoundaryTriad,Matrix.transpose_apply,Matrix.mul_apply,Fin.sum_univ_three,dot,n]
  change B.transpose*B=1 ∧ B.det=1
  refine ⟨?_,?_⟩
  · ext i j
    rw [e]
    fin_cases i <;> fin_cases j <;> norm_num [nn,nu,nv,un,uu,uv,vn,vu,vv,Matrix.one_apply]
  · calc
      _=dot n n := by
        simp [B,actualOriginalStableBoundaryTriad,Matrix.det_fin_three,n,cross3,dot]
        ring
      _=_ := nn

theorem the_actual_stable_boundary_triad_is_continuous_in_its_true_two_angular_columns :
    Continuous (fun x : Tangent×Tangent=>actualOriginalStableBoundaryTriad x.1 x.2) := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [actualOriginalStableBoundaryTriad,cross3,Matrix.vecHead,Matrix.vecTail] <;> fun_prop

private theorem oldPhysicalOrientedTriadsCompose
    (U V : SpinRealMatrix) (u : U.transpose*U=1) (v : V.transpose*V=1) (du : U.det=1) (dv : V.det=1) :
    (U*V).transpose*(U*V)=1 ∧ (U*V).det=1 := by
  constructor
  · rw [Matrix.transpose_mul]
    calc
      _=V.transpose*(U.transpose*U)*V := by simp only [Matrix.mul_assoc]
      _=_ := by rw [u,Matrix.mul_one,v]
  · rw [Matrix.det_mul,du,dv,one_mul]

theorem two_actual_positive_orthonormal_stable_triads_with_the_same_two_angular_columns_have_the_same_native_normal
    (A B : SpinRealMatrix) (ao : A.transpose*A=1) (ad : A.det=1) (bo : B.transpose*B=1) (bd : B.det=1)
    (one : ∀ i,A i 1=B i 1) (two : ∀ i,A i 2=B i 2) : A=B := by
  let M := A.transpose*B
  have aT := actual_physical_unit_matrix_has_both_transpose_inverse_laws A ao ad
  have p := oldPhysicalOrientedTriadsCompose A.transpose B
    (by rwa [Matrix.transpose_transpose]) bo (by rwa [Matrix.det_transpose]) bd
  have m₁ (i : Ix3) : M i 1=(1:SpinRealMatrix) i 1 := by
    have e := congrArg (fun N : SpinRealMatrix=>N i 1) ao
    simpa only [M,Matrix.mul_apply,one] using e
  have m₂ (i : Ix3) : M i 2=(1:SpinRealMatrix) i 2 := by
    have e := congrArg (fun N : SpinRealMatrix=>N i 2) ao
    simpa only [M,Matrix.mul_apply,two] using e
  have m₁₀ : M 1 0=0 := by
    have h := congrArg (fun N : SpinRealMatrix=>N 1 0) p.1
    change (M.transpose*M) 1 0=(1:SpinRealMatrix) 1 0 at h
    simpa [Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_three,m₁,Matrix.one_apply] using h
  have m₂₀ : M 2 0=0 := by
    have h := congrArg (fun N : SpinRealMatrix=>N 2 0) p.1
    change (M.transpose*M) 2 0=(1:SpinRealMatrix) 2 0 at h
    simpa [Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_three,m₂,Matrix.one_apply] using h
  have m₀₀ : M 0 0=1 := by
    have d : M.det=1 := p.2
    simpa [Matrix.det_fin_three,m₁,m₂,Matrix.one_apply] using d
  have h : M=1 := by
    ext i j
    fin_cases j
    · fin_cases i <;> norm_num [m₀₀,m₁₀,m₂₀,Matrix.one_apply]
    · exact m₁ i
    · exact m₂ i
  calc
    A=A*M := by rw [h,Matrix.mul_one]
    _=B := by dsimp only [M]; rw [←Matrix.mul_assoc,aT,Matrix.one_mul]

theorem the_same_genuine_angular_columns_and_their_native_metric_normal_produce_actual_old_boundary_spin_frames
    {X Y I : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (A : ActualSpatialMetricAtlas X) (o : RestActualSpatialClosedOrientedTwo A) (f : C(Y,X))
    (U : I→Set Y) (opened : ∀ i,IsOpen (U i)) (cover : ∀ y,∃i,y∈U i)
    (u v : I→X→Y→Tangent)
    (uc : ∀i p,ContinuousOn (u i p) (U i∩f ⁻¹' (A.chart p).source))
    (vc : ∀i p,ContinuousOn (v i p) (U i∩f ⁻¹' (A.chart p).source))
    (ortho : ∀i p y,y∈U i→f y∈(A.chart p).source→
      dot (u i p y) (u i p y)=1 ∧ dot (v i p y) (v i p y)=1 ∧ dot (u i p y) (v i p y)=0)
    (actualSO : ∀p q y,f y∈(A.chart p).source→f y∈(A.chart q).source→
      let R := A.signedSpinRotation o p q (A.chart p (f y))
      R.transpose*R=1 ∧ R.det=1)
    (chart : ∀i p q y,y∈U i→f y∈(A.chart p).source→f y∈(A.chart q).source→
      let R := A.signedSpinRotation o p q (A.chart p (f y))
      u i q y=R.mulVec (u i p y) ∧ v i q y=R.mulVec (v i p y))
    (c s : I→I→Y→ℝ)
    (angle : ∀i j p y,y∈U i→y∈U j→f y∈(A.chart p).source→
      u j p y=c i j y • u i p y+s i j y • v i p y ∧
      v j p y=(-s i j y) • u i p y+c i j y • v i p y)
    (L : ∀i j,C(↥(U i∩U j),NativeSpinQuaternion))
    (Lread : ∀i j y,nativeSpinQNorm (L i j y)=1 ∧
      nativeSpinQMatrix (L i j y)=actualNativeStableAngleBlock (c i j y.val) (s i j y.val))
    (Lcycle : ∀ i j k y (hi : y∈U i) (hj : y∈U j) (hk : y∈U k),
      nativeSpinQProduct (L i j ⟨y,hi,hj⟩) (L j k ⟨y,hj,hk⟩)=L i k ⟨y,hi,hk⟩) :
    ∃ B : ActualOriginalLocalBoundarySpinFrames A o f I,
      (∀i,B.U i=U i) ∧ ∀i p y,B.mat i p y=actualOriginalStableBoundaryTriad (u i p y) (v i p y) := by
  classical
  let V (i : I) (p : X) (y : Y) := actualOriginalStableBoundaryTriad (u i p y) (v i p y)
  let l (i j : I) (y : Y) :=
    if hy : y∈U i∩U j then L i j ⟨y,hy⟩ else actualSpinQOne
  have lEq (i j : I) (y : Y) (hi : y∈U i) (hj : y∈U j) : l i j y=L i j ⟨y,hi,hj⟩ := dif_pos ⟨hi,hj⟩
  have Vso (i : I) (p : X) (y : Y) (hy : y∈U i) (hp : f y∈(A.chart p).source) :
      (V i p y).transpose*V i p y=1 ∧ (V i p y).det=1 :=
    let g := ortho i p y hy hp
    the_actual_boundary_normal_and_the_two_genuine_orthonormal_angular_columns_make_the_original_positive_stable_triad
      _ _ g.1 g.2.1 g.2.2
  let B : ActualOriginalLocalBoundarySpinFrames A o f I := {
    U := U
    open_U := opened
    cover := cover
    mat := V
    cont := fun i p=>the_actual_stable_boundary_triad_is_continuous_in_its_true_two_angular_columns.comp_continuousOn
      ((uc i p).prodMk (vc i p))
    ortho := fun i p y h hp=>(Vso i p y h hp).1
    det := fun i p y h hp=>(Vso i p y h hp).2
    chart := by
      intro i p q y hy hp hq
      let R := A.signedSpinRotation o p q (A.chart p (f y))
      have RS := actualSO p q y hp hq
      have SS := Vso i p y hy hp
      have TS := Vso i q y hy hq
      have prod := oldPhysicalOrientedTriadsCompose R (V i p y) RS.1 SS.1 RS.2 SS.2
      have h := chart i p q y hy hp hq
      apply two_actual_positive_orthonormal_stable_triads_with_the_same_two_angular_columns_have_the_same_native_normal
        _ _ TS.1 TS.2 prod.1 prod.2
      · intro a
        change u i q y a=(R*V i p y) a 1
        rw [h.1]
        rfl
      · intro a
        change v i q y a=(R*V i p y) a 2
        rw [h.2]
        rfl
    spin := l
    spin_cont := by
      intro i j
      apply continuousOn_iff_continuous_domRestrict.mpr
      exact (L i j).continuous.congr (fun y=>(lEq i j y.val y.property.1 y.property.2).symm)
    spin_norm := fun i j y hi hj=>by
      rw [lEq i j y hi hj]
      exact (Lread i j ⟨y,hi,hj⟩).1
    comparison := by
      intro i j p y hi hj hp
      let C := actualNativeStableAngleBlock (c i j y) (s i j y)
      have eq : nativeSpinQMatrix (l i j y)=C := by
        rw [lEq i j y hi hj]
        exact (Lread i j ⟨y,hi,hj⟩).2
      rw [eq]
      have co : C.transpose*C=1 ∧ C.det=1 := by
        rw [←eq,actual_c30r_spin_quaternion_matrix_real_frame,actual_c30r_spin_quaternion_matrix_det,
          lEq i j y hi hj,(Lread i j ⟨y,hi,hj⟩).1,one_pow,one_pow,one_smul]
        exact ⟨rfl,rfl⟩
      have a := Vso i p y hi hp
      have b := Vso j p y hj hp
      have prod := oldPhysicalOrientedTriadsCompose (V i p y) C a.1 co.1 a.2 co.2
      obtain ⟨col₁,col₂⟩ := angle i j p y hi hj hp
      apply two_actual_positive_orthonormal_stable_triads_with_the_same_two_angular_columns_have_the_same_native_normal
        _ _ b.1 b.2 prod.1 prod.2
      · intro k
        change u j p y k=(V i p y*C) k 1
        rw [col₁]
        simp [V,C,actualOriginalStableBoundaryTriad,actualNativeStableAngleBlock,Matrix.mul_apply,
          Fin.sum_univ_three,Matrix.vecHead,Matrix.vecTail,Pi.smul_apply,smul_eq_mul] <;> ring
      · intro k
        change v j p y k=(V i p y*C) k 2
        rw [col₂]
        simp [V,C,actualOriginalStableBoundaryTriad,actualNativeStableAngleBlock,Matrix.mul_apply,
          Fin.sum_univ_three,Matrix.vecHead,Matrix.vecTail,Pi.smul_apply,smul_eq_mul]
        ring
    spin_cocycle := by
      intro i j k y hi hj hk
      rw [lEq i j y hi hj,lEq j k y hj hk,lEq i k y hi hk]
      exact Lcycle i j k y hi hj hk }
  exact ⟨B,fun _=>rfl,fun _ _ _=>rfl⟩

#print axioms the_actual_boundary_normal_and_the_two_genuine_orthonormal_angular_columns_make_the_original_positive_stable_triad
#print axioms the_same_genuine_angular_columns_and_their_native_metric_normal_produce_actual_old_boundary_spin_frames
end
end EMClassification.Tod3.SpinClifford
