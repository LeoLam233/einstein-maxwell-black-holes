import integration_tod3.SpinActualNativeConformalGamma

/-! Actual metric conformal change seen in the two positively
identified frames. The logarithmic differential and the connection
both come from the same λ²h, via coordinate Γ and differentiated
Cholesky frame; no independent changed spin connection occurs. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter
open scoped Topology ContDiff BigOperators
noncomputable section

def spinNativeOuter (v w : Tangent) : SpinRealMatrix := fun a b=>v a*w b

theorem native_spin_outer_conjugate (P F : SpinRealMatrix) (v w : Tangent) :
    P*spinNativeOuter v w*F=spinNativeOuter (P.mulVec v) (F.transpose.mulVec w) := by
  have L : P*spinNativeOuter v w=spinNativeOuter (P.mulVec v) w := by
    ext i j
    simp only [Matrix.mul_apply,spinNativeOuter,Matrix.mulVec,dotProduct,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [L]
  ext i j
  simp only [Matrix.mul_apply,spinNativeOuter,Matrix.mulVec,dotProduct,
    Matrix.transpose_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem native_spin_frame_conformal_matrix_cancel
    (P F G K dP : SpinRealMatrix) (l e : ℝ) (l₀ : l≠0) :
    actualSpinFrameConnectionMatrix (l • P) (l⁻¹ • F) (G+e • (1:SpinRealMatrix)+K)
      (l • dP+(l*e) • P)=actualSpinFrameConnectionMatrix P F G dP+P*K*F := by
  have Z : (l • P)*(G+e • (1:SpinRealMatrix)+K)-(l • dP+(l*e) • P)=
      l • (P*G-dP+P*K) := by
    simp only [Matrix.smul_mul,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,
      smul_add,smul_sub,smul_smul]
    rw [mul_comm e l]
    abel
  unfold actualSpinFrameConnectionMatrix
  rw [Z,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_inv_cancel₀ l₀,one_smul,Matrix.add_mul]

theorem actual_native_spin_conformal_connection_matrix
    (h : SpatialCov2) (ℓ : SpaceModel→ℝ) (H : ∀ a b,ContDiff ℝ ∞ (fun y=>h y a b))
    (sy : ∀ y a b,h y a b=h y b a)
    (po : ∀ y (v : Tangent),v≠0→0<spinPhysicalQuadratic (h y) v)
    (lp : ∀ y,0<ℓ y) (x : SpaceModel) (ld : DifferentiableAt ℝ ℓ x) (i : Ix3) :
    let P := actualSpinCoframe (h x)
    let F := actualSpinFrame (h x)
    let V := fun a=>(P a i)
    let E := F.transpose.mulVec (nativeSpinConformalLogDifferential ℓ x)
    actualNativeSpinConnection (nativeSpinConformalMetric h ℓ) i x=
      actualNativeSpinConnection h i x+spinNativeOuter V E-spinNativeOuter E V := by
  dsimp only
  let B := nativeSpinConformalMetric h ℓ
  let PP := fun y=>actualSpinCoframe (h y)
  let P := PP x
  let F := actualSpinFrame (h x)
  let e := nativeSpinConformalLogDifferential ℓ x
  let v : Tangent := fun j=>(1:SpinRealMatrix) j i
  let V : Tangent := fun j=>P j i
  let E := F.transpose.mulVec e
  let w : Tangent := fun j=>h x i j
  let t := ((h x)⁻¹).mulVec e
  let G := actualNativeSpinGamma h i x
  let K := spinNativeOuter v e-spinNativeOuter t w
  let dP := actualNativeSpinPartialMatrix PP i x
  have A (y : SpaceModel) : actualSpinCoframe (B y)=ℓ y • PP y :=
    actual_native_spin_cholesky_conformal (h y) (ℓ y) (lp y) (sy y) (po y)
  have F' : actualSpinFrame (B x)=(ℓ x)⁻¹ • F :=
    actual_native_spin_dual_frame_conformal (h x) (ℓ x) (lp x) (sy x) (po x)
  have lD : normCutSpatialPartial ℓ x i=ℓ x*e i := by
    change normCutSpatialPartial ℓ x i=ℓ x*(normCutSpatialPartial ℓ x i/ℓ x)
    field_simp [(lp x).ne']
  have pd (a b : Ix3) : DifferentiableAt ℝ (fun y=>PP y a b) x :=
    (contDiffOn_univ.mp ((actual_native_spin_frames_smooth univ h
      (fun a b=>(H a b).contDiffOn) (fun y _=>sy y) (fun y _=>po y)).1 a b)).differentiable (by simp) x
  have P' : actualNativeSpinPartialMatrix (fun y=>actualSpinCoframe (B y)) i x=
      ℓ x • dP+(ℓ x*e i) • P := by
    ext a b
    change normCutSpatialPartial (fun y=>actualSpinCoframe (B y) a b) x i=
      ℓ x*normCutSpatialPartial (fun y=>PP y a b) x i+(ℓ x*e i)*PP x a b
    simp only [A,Matrix.smul_apply,smul_eq_mul]
    rw [actual_native_spin_scalar_axis_mul _ _ x i ld (pd a b),lD]
    ring
  have C : actualNativeSpinGamma B i x=G+e i • (1:SpinRealMatrix)+K := by
    ext a b
    have T := actual_native_spin_conformal_Gamma h ℓ x (lp x) ld
      (fun a b=>(H a b).differentiable (by simp) x) (sy x) (po x) i a b
    change actualNativeSpinGamma B i x a b=
      G a b+e i*(1:SpinRealMatrix) a b+(v a*e b-t a*w b)
    change actualNativeSpinGamma B i x a b=
      G a b+e i*(1:SpinRealMatrix) a b+e b*v a-t a*w b at T
    rw [T]
    ring
  obtain ⟨J,_⟩ := actual_spin_coframe_dual_exact (h x) (sy x) (po x)
  obtain ⟨Gm,_⟩ := actual_spin_coframe_gram_positive (h x) (sy x) (po x)
  have detJ : P*F=1 := J
  have dotP : P.transpose*P=h x := Gm
  have z0 : P.mulVec v=V := by
    funext k
    change (∑ j,P k j*(1:SpinRealMatrix) j i)=P k i
    rw [←Matrix.mul_apply,Matrix.mul_one]
  have z1 : P.mulVec t=E := by
    change P.mulVec (((h x)⁻¹).mulVec e)=_
    rw [Matrix.mulVec_mulVec,actual_native_spin_h_inverse_same_frame (h x) (sy x) (po x),
      ←Matrix.mul_assoc,detJ,Matrix.one_mul]
  have z2 : F.transpose.mulVec w=V := by
    have R : w=(h x).mulVec v := by
      funext k
      change h x i k=(∑ j,h x k j*(1:SpinRealMatrix) j i)
      rw [←Matrix.mul_apply,Matrix.mul_one,sy x i k]
    have r : F.transpose*P.transpose=1 := by rw [←Matrix.transpose_mul,detJ,Matrix.transpose_one]
    rw [R,Matrix.mulVec_mulVec,←dotP,←Matrix.mul_assoc,r,Matrix.one_mul,z0]
  change actualSpinFrameConnectionMatrix (actualSpinCoframe (B x)) (actualSpinFrame (B x))
    (actualNativeSpinGamma B i x) (actualNativeSpinPartialMatrix (fun y=>actualSpinCoframe (B y)) i x)=
    actualNativeSpinConnection h i x+spinNativeOuter V E-spinNativeOuter E V
  rw [A x,F',C,P',native_spin_frame_conformal_matrix_cancel _ _ _ _ _ _ _ (lp x).ne']
  change actualNativeSpinConnection h i x+P*K*F=_
  simp only [K,Matrix.mul_sub,Matrix.sub_mul,native_spin_outer_conjugate,z0,z1,z2]
  abel

#print axioms native_spin_outer_conjugate
#print axioms native_spin_frame_conformal_matrix_cancel
#print axioms actual_native_spin_conformal_connection_matrix
end
end EMClassification.Tod3.SpinClifford
