import integration_tod3.SpinActualNativeAsymptoticFrame
import integration_tod3.SpinBoundaryEnergyActual
import integration_tod3.SpinActualNativeSpinCurrent

/-! The true physical norm of the constant-component spinor's Dirac
residual is controlled by the original frame and rotation
coefficients. This estimate records the scalar norm, including zero
components, instead of using equivalence with an unrelated norm. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter
open scoped Topology ContDiff BigOperators
noncomputable section

def actualSpinFiberNorm (z : Spin) : ℝ := Real.sqrt (sqSpin z)

theorem actual_spin_fiber_norm_triangle (u v : Spin) :
    actualSpinFiberNorm (u+v)≤actualSpinFiberNorm u+actualSpinFiberNorm v := by
  have un : 0≤sqSpin u := by unfold sqSpin hRe; nlinarith only [sq_nonneg (u 0).re,sq_nonneg (u 0).im,sq_nonneg (u 1).re,sq_nonneg (u 1).im]
  have vn : 0≤sqSpin v := by unfold sqSpin hRe; nlinarith only [sq_nonneg (v 0).re,sq_nonneg (v 0).im,sq_nonneg (v 1).re,sq_nonneg (v 1).im]
  have X : sqSpin (u+v)=sqSpin u+sqSpin v+2*hRe u v := by spin_components
  have H := Real.le_sqrt_of_sq_le (actual_Hermitian_cauchy_sq u v)
  rw [Real.sqrt_mul un] at H
  unfold actualSpinFiberNorm
  rw [Real.sqrt_le_iff]
  exact ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),by
    nlinarith only [X,H,Real.sq_sqrt un,Real.sq_sqrt vn]⟩

theorem actual_spin_fiber_norm_smul (r : ℝ) (z : Spin) :
    actualSpinFiberNorm ((r:ℂ) • z)=|r| * actualSpinFiberNorm z := by
  have X : sqSpin ((r:ℂ) • z)=r^2*sqSpin z := by spin_components
  unfold actualSpinFiberNorm
  rw [X,Real.sqrt_mul (sq_nonneg r),Real.sqrt_sq_eq_abs]

theorem actual_spin_fiber_norm_cl (i : Ix3) (z : Spin) :
    actualSpinFiberNorm (cl i z)=actualSpinFiberNorm z := by
  have E : sqSpin (cl i z)=sqSpin z := by fin_cases i <;> spin_components
  unfold actualSpinFiberNorm
  rw [E]

theorem actual_spin_fiber_norm_clV (v : Tangent) (z : Spin) :
    actualSpinFiberNorm (clV v z)=Real.sqrt (dot v v)*actualSpinFiberNorm z := by
  unfold actualSpinFiberNorm
  rw [paired_clifford_norm,Real.sqrt_mul]
  unfold dot
  nlinarith only [sq_nonneg (v 0),sq_nonneg (v 1),sq_nonneg (v 2)]

theorem actual_spin_rotation_fiber_norm_bound (a : Tangent) (z : Spin) :
    actualSpinFiberNorm (writtenSpinConnection a z)≤
      ((|a 0|+|a 1|+|a 2|)/2)*actualSpinFiberNorm z := by
  let u := (((a 0/2:ℝ):ℂ)) • cl 0 (cl 1 z)
  let v := (((a 1/2:ℝ):ℂ)) • cl 0 (cl 2 z)
  let w := (((a 2/2:ℝ):ℂ)) • cl 1 (cl 2 z)
  change actualSpinFiberNorm (u+v+w)≤_
  have E := (actual_spin_fiber_norm_triangle (u+v) w).trans
    (add_le_add (actual_spin_fiber_norm_triangle u v) le_rfl)
  change actualSpinFiberNorm (u+v+w)≤actualSpinFiberNorm u+actualSpinFiberNorm v+actualSpinFiberNorm w at E
  simp only [u,v,w,actual_spin_fiber_norm_smul,actual_spin_fiber_norm_cl,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at E
  convert E using 1
  ring

theorem actual_spin_fiber_norm_sum {ι : Type*} (T : Finset ι) (q : ι→Spin) :
    actualSpinFiberNorm (∑ i∈T,q i)≤∑ i∈T,actualSpinFiberNorm (q i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [actualSpinFiberNorm,sqSpin,hRe]
  | @insert i s ih eq =>
    rw [Finset.sum_insert ih,Finset.sum_insert ih]
    exact (actual_spin_fiber_norm_triangle _ _).trans (add_le_add le_rfl eq)

theorem actual_native_constant_Dirac_frame_price (h : SpatialCov2) (x : SpaceModel)
    (z : Spin) (M K : ℝ) (Mp : 0≤M)
    (rows : ∀ i,Real.sqrt (dot (actualNativeSpinFrameRow h x i) (actualNativeSpinFrameRow h x i))≤M)
    (conn : ∀ i k,|actualNativeSpinFrameGamma h x i k|≤K) :
    actualSpinFiberNorm (actualNativeCovariantDirac h (fun _=>z) x)≤
      (9/2)*M*K*actualSpinFiberNorm z := by
  let W := fun i=>actualNativeSpinFrameRow h x i
  let A := fun i=>actualNativeSpinFrameGamma h x i
  have zero (i : Ix3) : actualNativeSpinPartial i (fun _=>z) x=0 := by
    funext a
    unfold actualNativeSpinPartial
    rw [(hasFDerivAt_const (𝕜:=ℝ) (z a) x).fderiv]
    rfl
  have S (i : Ix3) : actualSpinFiberNorm (clV (W i) (writtenSpinConnection (A i) z))≤
      (3/2)*M*K*actualSpinFiberNorm z := by
    rw [actual_spin_fiber_norm_clV]
    have e (j : Ix3) : |A i j|≤K := conn i j
    have Cp : (|A i 0|+|A i 1|+|A i 2|)/2≤(3/2)*K := by linarith only [e 0,e 1,e 2]
    have np : 0≤actualSpinFiberNorm z := Real.sqrt_nonneg _
    have nc : 0≤actualSpinFiberNorm (writtenSpinConnection (A i) z) := Real.sqrt_nonneg _
    calc
      _≤M*actualSpinFiberNorm (writtenSpinConnection (A i) z) :=
        mul_le_mul_of_nonneg_right (rows i) nc
      _≤M*(((|A i 0|+|A i 1|+|A i 2|)/2)*actualSpinFiberNorm z) :=
        mul_le_mul_of_nonneg_left (actual_spin_rotation_fiber_norm_bound (A i) z) Mp
      _≤M*((3/2)*K*actualSpinFiberNorm z) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right Cp np) Mp
      _=_ := by ring
  unfold actualNativeCovariantDirac actualCovariantDiracJet
  simp only [zero,zero_add]
  refine (actual_spin_fiber_norm_sum Finset.univ _).trans ((Finset.sum_le_sum (fun i _=>S i)).trans ?_)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  apply le_of_eq
  ring

#print axioms actual_spin_fiber_norm_triangle
#print axioms actual_spin_rotation_fiber_norm_bound
#print axioms actual_native_constant_Dirac_frame_price
end
end EMClassification.Tod3.SpinClifford
