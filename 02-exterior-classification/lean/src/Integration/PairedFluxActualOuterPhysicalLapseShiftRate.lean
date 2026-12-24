import integration_tod3.PairedFluxActualOriginalUnitErnstFourPrices
import integration_tod3.PairedFluxActualOuterLambdaLogRadialPrice
import integration_tod3.PairedFluxActualOuterSignedRadialLogIntegral
import integration_tod3.SpinActualOuterSameFrameFirstPrice

/-! C30R physical radial estimate from the registered graph.
The same comparison Λ≤N≤m already provides enough shift decay for
the cylinder integrating factor. No analytic bound on v's Hessian
or its improved Newton asymptotic is an input here. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 RestHarmonic RestNewton SpinClifford PairedGeometry SwitchedFlux
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 16000000

theorem actual_outer_same_lapse_and_shift_from_true_scalar_comparison
    (S : ActualPairSlot) (X : V3) (r l A Λ b : ℝ)
    (r₀ : 0<r) (l₁ : 1≤l) (lr : l≤r) (A₁ : 1≤A)
    (Λ₀ : r/2≤Λ) (P₀ : r/2≤S.p) (ΛN : Λ≤S.n)
    (sq : Λ^2=S.p^2+b^2+S.a^2+S.j^2-1)
    (Pval : |S.p-r|≤A*l) (bval : |b|≤A*l)
    (aval : |S.a|≤A) (jval : |S.j|≤A)
    (shift : sq3 X-S.n^2= -(Λ^2)) :
    |S.n-r|≤(4*A^2+A+1)*l ∧
    sq3 (S.n⁻¹ • X)≤(4+16*A^2)*l/r ∧ |b/S.m|≤2*A*l/r := by
  have np : 0<S.n := (half_pos r₀).trans_le (Λ₀.trans ΛN)
  have lp : 0<Λ := (half_pos r₀).trans_le Λ₀
  have l0 : 0≤l := zero_le_one.trans l₁
  have A0 : 0≤A := zero_le_one.trans A₁
  let t : Ix3→ℝ := fun i=>if i=0 then 1 else 0
  have tB (i : Ix3) : |t i|≤1 := by by_cases H : i=0 <;> simp [t,H]
  have ts : ∑ i,(t i)^2=1 := by simp [t]
  have V := actual_outer_sqrt_ernst_same_log_radial_price r l A Λ S.p b S.a S.j
    t (fun i=>S.p*t i/Λ) t 0 0 0 r₀ l₁ lr A₁ Λ₀ P₀ sq
    (fun i=>by simp only [Pi.zero_apply,mul_zero,add_zero]; field_simp [lp.ne'])
    tB ts Pval bval aval jval
    (fun i=>by rw [sub_self,abs_zero]; positivity)
    (fun i=>by simp only [Pi.zero_apply,abs_zero]; positivity)
    (fun i=>by simp only [Pi.zero_apply,abs_zero]; positivity)
    (fun i=>by simp only [Pi.zero_apply,abs_zero]; positivity)
  have AB : |Λ-S.p|≤4*A^2*l := by
    refine V.1.trans ((div_le_iff₀ r₀).mpr ?_)
    have Q := mul_le_mul_of_nonneg_left lr (show 0≤4*A^2*l by positivity)
    nlinarith only [Q]
  have U : S.m≤S.p+1 := by
    rw [S.m_exact]
    nlinarith only [sq_nonneg S.a,sq_nonneg S.j]
  have L : |S.n-r|≤(4*A^2+A+1)*l := by
    have H := abs_le.mp V.2.1
    have P := abs_le.mp Pval
    exact abs_le.mpr ⟨by nlinarith only [H.1,ΛN,l0],by
      nlinarith only [P.2,S.lapse_compare,U,l₁,mul_nonneg (sq_nonneg A) l0]⟩
  have d : S.n-Λ≤(1+4*A^2)*l := by
    have Z := abs_le.mp AB
    nlinarith only [Z.1,l₁,S.lapse_compare,U]
  have rN := Λ₀.trans ΛN
  have price : (S.n-Λ)*(S.n+Λ)≤((4+16*A^2)*l/r)*S.n^2 := by
    have P : (S.n-Λ)*(S.n+Λ)≤(2*(1+4*A^2)*l)*S.n := by
      have T := mul_le_mul d (show S.n+Λ≤2*S.n by linarith only [ΛN])
        (by linarith only [np,lp]) (by positivity : 0≤(1+4*A^2)*l)
      exact T.trans_eq (by ring)
    have R := mul_le_mul_of_nonneg_left (show r≤2*S.n by linarith only [rN])
      (show 0≤(2*(1+4*A^2)*l)*S.n by positivity)
    have B : (2*(1+4*A^2)*l)*S.n≤((4+16*A^2)*l*S.n^2)/r :=
      (le_div_iff₀ r₀).2 (by nlinarith only [R])
    exact (P.trans B).trans_eq (by ring)
  have Sprice : sq3 (S.n⁻¹ • X)≤(4+16*A^2)*l/r := by
    rw [actual_outer_sq3_scale,show sq3 X=(S.n-Λ)*(S.n+Λ) by nlinarith only [shift]]
    refine (mul_le_mul_of_nonneg_left price (sq_nonneg _)).trans_eq ?_
    field_simp [r₀.ne',np.ne']
  have Bprice : |b/S.m|≤2*A*l/r := by
    rw [abs_div,abs_of_pos S.m_pos]
    refine (div_le_div_of_nonneg_right bval S.m_pos.le).trans ?_
    have B := div_le_div_of_nonneg_left (mul_nonneg A0 l0)
      (half_pos r₀) (rN.trans S.lapse_compare)
    exact B.trans_eq (by ring)
  exact ⟨L,Sprice,Bprice⟩

theorem actual_outer_same_frame_native_derivative_price
    (h : SpatialCov2) (f : SpaceModel→ℝ) (x : SpaceModel) (r N B : ℝ)
    (rp : 0<r) (rN : r/2≤N) (B₀ : 0≤B)
    (hd : IsUnit (h x).det) (sy : ∀ i j,h x i j=h x j i)
    (po : ∀ v : V3,v≠0→0<spinPhysicalQuadratic (h x) v)
    (I : ∀ i j,|((r^2 • h x)⁻¹) i j|≤2)
    (b : ∀ i,|graphDir (endUnitAxis i) f x|≤B) :
    sq3 (N⁻¹ • actualNativeFrameD h f x)≤(9*B)^2 := by
  let d := fun i=>graphDir (endUnitAxis i) f x
  have np : 0<N := (half_pos rp).trans_le rN
  change sq3 (N⁻¹ • (actualSpinFrame (h x)).transpose.mulVec d)≤_
  rw [actual_spin_outer_normalized_native_covector_same_scaled_metric _ _ _ _ rp.ne' hd sy po]
  have q : |r/N|≤2 := by
    rw [abs_of_pos (div_pos rp np)]
    exact (div_le_iff₀ np).mpr (by linarith only [rN])
  have bd (i : Ix3) : |((r/N) • d) i|≤2*B := by
    rw [Pi.smul_apply,smul_eq_mul,abs_mul]
    exact mul_le_mul q (b i) (abs_nonneg _) (by norm_num)
  refine ((le_abs_self _).trans (actual_spin_outer_bounded_cartesian_physical_quadratic _ _ 2 (2*B)
    (by norm_num) (by positivity) I bd)).trans ?_
  nlinarith only [sq_nonneg B]

#print axioms actual_outer_same_lapse_and_shift_from_true_scalar_comparison
#print axioms actual_outer_same_frame_native_derivative_price
end
end EMClassification.Tod3.SpinEnd
