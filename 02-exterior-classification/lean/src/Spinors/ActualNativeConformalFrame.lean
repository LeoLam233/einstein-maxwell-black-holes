import integration_tod3.SpinActualNativeGammaSmooth

/-! The actual native oriented frames of h and ℓ²h are identified by
positive multiplication.  This is the physical frame identification
used in the construction of the distinguished growing test. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter
open scoped Topology ContDiff BigOperators
noncomputable section

def nativeSpinConformalMetric (h : SpatialCov2) (ℓ : SpaceModel→ℝ) : SpatialCov2 :=
  fun x=>(ℓ x)^2 • h x

theorem actual_native_spin_conformal_metric_positive
    (g : SpinRealMatrix) (l : ℝ) (lp : 0<l)
    (p : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic g v) :
    ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (l^2 • g) v := by
  intro v v0
  have E : spinPhysicalQuadratic (l^2 • g) v=l^2*spinPhysicalQuadratic g v := by
    unfold spinPhysicalQuadratic
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change l^2*g i j*v i*v j=l^2*(g i j*v i*v j)
    ring
  rw [E]
  exact mul_pos (sq_pos_of_pos lp) (p v v0)

theorem actual_native_spin_cholesky_conformal
    (g : SpinRealMatrix) (l : ℝ) (lp : 0<l)
    (s : ∀ i j,g i j=g j i)
    (p : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic g v) :
    actualSpinCoframe (l^2 • g)=l • actualSpinCoframe g := by
  let B := l^2 • g
  obtain ⟨pa,pb,pc,_⟩ := actual_spin_cholesky_coefficients g s p
  have pa0 : cholP g≠0 := (Real.sqrt_pos.2 pa).ne'
  have ps0 : cholS g≠0 := (Real.sqrt_pos.2 pb).ne'
  have P : cholP B=l*cholP g := by
    change Real.sqrt (l^2*g 0 0)=l*Real.sqrt (g 0 0)
    rw [Real.sqrt_mul (sq_nonneg l),Real.sqrt_sq lp.le]
  have Q : cholQ B=l*cholQ g := by
    unfold cholQ
    rw [P]
    change l^2*g 0 1/(l*cholP g)=l*(g 0 1/cholP g)
    field_simp [lp.ne',pa0]
  have R : cholR B=l*cholR g := by
    unfold cholR
    rw [P]
    change l^2*g 0 2/(l*cholP g)=l*(g 0 2/cholP g)
    field_simp [lp.ne',pa0]
  have S : cholS B=l*cholS g := by
    unfold cholS
    have E : cholS2 B=l^2*cholS2 g := by
      unfold cholS2
      rw [Q]
      change l^2*g 1 1-(l*cholQ g)^2=l^2*(g 1 1-(cholQ g)^2)
      ring
    rw [E,Real.sqrt_mul (sq_nonneg l),Real.sqrt_sq lp.le]
  have U : cholU B=l*cholU g := by
    unfold cholU
    rw [Q,R,S]
    change (l^2*g 1 2-(l*cholQ g)*(l*cholR g))/(l*cholS g)=
      l*((g 1 2-cholQ g*cholR g)/cholS g)
    field_simp [lp.ne',ps0]
  have W : cholW B=l*cholW g := by
    unfold cholW
    have E : cholW2 B=l^2*cholW2 g := by
      unfold cholW2
      rw [R,U]
      change l^2*g 2 2-(l*cholR g)^2-(l*cholU g)^2=
        l^2*(g 2 2-(cholR g)^2-(cholU g)^2)
      ring
    rw [E,Real.sqrt_mul (sq_nonneg l),Real.sqrt_sq lp.le]
  change actualSpinCoframe B=l • actualSpinCoframe g
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [actualSpinCoframe,P,Q,R,S,U,W]

theorem actual_native_spin_dual_frame_conformal
    (g : SpinRealMatrix) (l : ℝ) (lp : 0<l)
    (s : ∀ i j,g i j=g j i)
    (p : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic g v) :
    actualSpinFrame (l^2 • g)=l⁻¹ • actualSpinFrame g := by
  let B := l^2 • g
  let F := actualSpinFrame g
  let P := actualSpinCoframe g
  let F' := actualSpinFrame B
  let P' := actualSpinCoframe B
  have S (i j : Ix3) : B i j=B j i := by
    change l^2*g i j=l^2*g j i
    rw [s i j]
  obtain ⟨J,_⟩ := actual_spin_coframe_dual_exact g s p
  obtain ⟨_,J'⟩ := actual_spin_coframe_dual_exact B S (actual_native_spin_conformal_metric_positive g l lp p)
  have P₀ : P'=l • P := actual_native_spin_cholesky_conformal g l lp s p
  have E : P'*(l⁻¹ • F)=1 := by
    rw [P₀,Matrix.smul_mul,Matrix.mul_smul,smul_smul, mul_inv_cancel₀ lp.ne',one_smul]
    exact J
  change F'=l⁻¹ • F
  calc
    F'=F'*(P'*(l⁻¹ • F)) := by rw [E,Matrix.mul_one]
    _=(F'*P')*(l⁻¹ • F) := (Matrix.mul_assoc _ _ _).symm
    _=l⁻¹ • F := by rw [show F'*P'=1 from J',Matrix.one_mul]

#print axioms actual_native_spin_conformal_metric_positive
#print axioms actual_native_spin_cholesky_conformal
#print axioms actual_native_spin_dual_frame_conformal
end
end EMClassification.Tod3.SpinClifford
