import integration_tod3.SpinActualNativeNormalLichnerowicz
import integration_tod3.SpinActualNativePointwiseNull

/-! True three-dimensional spin curvature can annihilate a nonzero
spinor only when the original real Riemann curvature is zero.
The lift is injective on a single nonzero test spinor, so the
original Ricci-eigenframe argument can be replaced by its exact
Clifford algebra without choosing a frame of eigenvectors. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter SpinCompactness
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actual_spin_lift_rotation_squared_norm (a : Tangent) (z : Spin) :
    sqSpin (writtenSpinConnection a z)=(dot a a/4)*sqSpin z := by
  unfold writtenSpinConnection
  spin_components

theorem actual_spin_lift_zero_forces_rotation_zero
    (a : Tangent) (z : Spin) (zn : z≠0) (E : writtenSpinConnection a z=0) : a=0 := by
  have Nz : sqSpin z≠0 := fun h=>zn (actual_sqSpin_zero_forces_zero h)
  have F := actual_spin_lift_rotation_squared_norm a z
  rw [E,show sqSpin (0:Spin)=0 by simp [sqSpin,hRe]] at F
  have D : dot a a/4=0 := (mul_eq_zero.mp F.symm).resolve_right Nz
  funext i
  have a0 : a 0=0 := by unfold dot at D; nlinarith only [D,sq_nonneg (a 0),sq_nonneg (a 1),sq_nonneg (a 2)]
  have a1 : a 1=0 := by unfold dot at D; nlinarith only [D,sq_nonneg (a 0),sq_nonneg (a 1),sq_nonneg (a 2)]
  have a2 : a 2=0 := by unfold dot at D; nlinarith only [D,sq_nonneg (a 0),sq_nonneg (a 1),sq_nonneg (a 2)]
  fin_cases i
  · exact a0
  · exact a1
  · exact a2

theorem actual_native_spin_connection_matrix_smooth
    (h : SpatialCov2) (H : ∀ a b,ContDiff ℝ ∞ (fun y=>h y a b))
    (sy : ∀ y a b,h y a b=h y b a)
    (po : ∀ y (v : Tangent),v≠0→0<spinPhysicalQuadratic (h y) v)
    (i a b : Ix3) :
    ContDiff ℝ ∞ (fun y=>actualNativeSpinConnection h i y a b) := by
  let P := fun y=>actualSpinCoframe (h y)
  let F := fun y=>actualSpinFrame (h y)
  let Γ := actualNativeSpinGamma h i
  obtain ⟨p,f⟩ := actual_native_spin_frames_smooth univ h (fun a b=>(H a b).contDiffOn)
    (fun y _=>sy y) (fun y _=>po y)
  have Γs := actual_native_spin_Gamma_smooth univ isOpen_univ h
    (fun a b=>(H a b).contDiffOn) (fun y _=>sy y) (fun y _=>po y) i
  exact contDiffOn_univ.mp (actual_native_spin_matrix_product_smooth univ
    (fun y=>P y*Γ y-actualNativeSpinPartialMatrix P i y) F
    (fun a b=>(actual_native_spin_matrix_product_smooth univ P Γ p Γs a b).sub
      (actual_native_spin_PartialMatrix_smooth univ isOpen_univ P p i a b)) f a b)

theorem actual_native_skew_spin_curvature
    (A : Ix3→SpaceModel→SpinRealMatrix)
    (sk : ∀ i y,(A i y).transpose+A i y=0)
    (Ad : ∀ i a b,ContDiff ℝ ∞ (fun y=>A i y a b))
    (x : SpaceModel) (i j : Ix3) :
    (actualNativeSpinMatrixCurvature A i j x).transpose+
      actualNativeSpinMatrixCurvature A i j x=0 := by
  have B (i : Ix3) (y : SpaceModel) : (A i y).transpose= -(A i y) :=
    eq_neg_of_add_eq_zero_left (sk i y)
  have R (i j : Ix3) : (actualNativeSpinPartialMatrix (A j) i x).transpose=
      -(actualNativeSpinPartialMatrix (A j) i x) := by
    have Q : (fun y=>(A j y).transpose)=ᶠ[𝓝 x] (fun y=>(0:SpinRealMatrix)-A j y) :=
      Filter.Eventually.of_forall (fun y=>by
        change (A j y).transpose=0-A j y
        rw [B j y,zero_sub])
    have E := actual_native_spin_PartialMatrix_germ Q i
    rw [actual_native_spin_PartialMatrix_transpose,
      actual_native_spin_PartialMatrix_sub (fun _=>0) (A j) i x
        (fun _ _=>differentiableAt_const _) (fun a b=>(Ad j a b).differentiable (by simp) x),
      actual_native_spin_PartialMatrix_const,zero_sub] at E
    exact E
  unfold actualNativeSpinMatrixCurvature
  simp only [Matrix.transpose_add,Matrix.transpose_sub,Matrix.transpose_mul,R,B,neg_mul_neg]
  abel

theorem actual_native_skew_coefficients_zero_implies_matrix_zero (A : SpinRealMatrix)
    (sk : A.transpose+A=0) (z : actualSpinSkewCoefficients A=0) : A=0 := by
  have eq (v : Tangent) : A.mulVec v=0 := by
    rw [actual_skew_coefficients_read_frame_contact A sk v,z]
    funext a
    fin_cases a <;> simp [actualRotationAction]
  ext a b
  have H := congrFun (eq (fun j=>(1:SpinRealMatrix) j b)) a
  change (∑ j,A a j*(1:SpinRealMatrix) j b)=0 at H
  rw [←Matrix.mul_apply,Matrix.mul_one] at H
  exact H

theorem actual_native_parallel_spinor_forces_true_Riemann_zero
    (h : SpatialCov2) (H : ∀ a b,ContDiff ℝ ∞ (fun y=>h y a b))
    (sy : ∀ y a b,h y a b=h y b a)
    (po : ∀ y (v : Tangent),v≠0→0<spinPhysicalQuadratic (h y) v)
    (Ω : Set SpaceModel) (O : IsOpen Ω) (x : SpaceModel) (hx : x∈Ω)
    (z : SpaceModel→Spin) (Z : ∀ a,ContDiff ℝ ∞ (fun y=>z y a))
    (parallel : ∀ y∈Ω,∀ i,actualNativeSpinCov h i z y=0) (nonzero : z x≠0)
    (i j : Ix3) :
    actualNativeOriginalRiemannMatrix h i j x=0 := by
  let P := actualSpinCoframe (h x)
  let F := actualSpinFrame (h x)
  let R := actualNativeOriginalRiemannMatrix h i j x
  let A := actualNativeSpinConnection h
  have D (i j : Ix3) : actualNativeSpinCov h i (actualNativeSpinCov h j z) x=0 := by
    have nb : ∀ᶠ y in 𝓝 x,y∈Ω := O.mem_nhds hx
    have E : actualNativeSpinCov h j z=ᶠ[𝓝 x] (fun _=>0) :=
      nb.mono (fun y hy=>parallel y hy j)
    have K : actualNativeSpinPartial i (actualNativeSpinCov h j z) x=0 := by
      funext a
      have L : (fun y=>actualNativeSpinCov h j z y a)=ᶠ[𝓝 x] (fun _=>(0:ℂ)) :=
        E.mono (fun y z=>congrFun z a)
      unfold actualNativeSpinPartial
      rw [L.fderiv_eq,(hasFDerivAt_const (𝕜:=ℝ) (0:ℂ) x).fderiv]
      rfl
    change actualNativeSpinPartial i (actualNativeSpinCov h j z) x+
      writtenSpinConnection (actualNativeSpinFrameGamma h x i) (actualNativeSpinCov h j z x)=0
    rw [K,parallel x hx j]
    simp [writtenSpinConnection,cl]
  have K := actual_physical_cube_spin_curvature_lift h H sy po (fun y=>z (actualSpaceCubeCL.symm y))
    (fun a=>(Z a).comp actualSpaceCubeCL.symm.contDiff) i j x
  rw [actual_native_spin_cov_twice_transport h H sy po z Z,
    actual_native_spin_cov_twice_transport h H sy po z Z,D,D,sub_self,actualSpaceCubeCL.symm_apply_apply] at K
  have E : actualSpinSkewCoefficients (P*R*F)=0 :=
    actual_spin_lift_zero_forces_rotation_zero _ (z x) nonzero K.symm
  have S : actualNativeSpinMatrixCurvature A i j x=P*R*F :=
    actual_native_spin_frameCurvature_original_Riemann univ isOpen_univ h x (mem_univ x)
      (fun a b=>(H a b).contDiffOn) (fun y _=>sy y) (fun y _=>po y) i j
  have ask : ∀ k y,(A k y).transpose+A k y=0 := fun k y=>
    (actual_native_same_h_produces_spin_connection univ isOpen_univ h y (mem_univ y)
      (fun a b=>(H a b).contDiffOn) (fun y _=>sy y) (fun y _=>po y) k).1
  have sk : (P*R*F).transpose+P*R*F=0 := by
    rw [←S]
    exact actual_native_skew_spin_curvature A ask (actual_native_spin_connection_matrix_smooth h H sy po) x i j
  have Y := actual_native_skew_coefficients_zero_implies_matrix_zero (P*R*F) sk E
  have J : F*P=1 := (actual_spin_coframe_dual_exact (h x) (sy x) (po x)).2
  have back : F*(P*R*F)*P=R := by
    calc
      _=(F*P)*R*(F*P) := by simp only [Matrix.mul_assoc]
      _=R := by rw [J,Matrix.one_mul,Matrix.mul_one]
  change R=0
  rw [←back,Y,Matrix.mul_zero,Matrix.zero_mul]

#print axioms actual_spin_lift_zero_forces_rotation_zero
#print axioms actual_native_skew_spin_curvature
#print axioms actual_native_parallel_spinor_forces_true_Riemann_zero
end
end EMClassification.Tod3.SpinClifford
