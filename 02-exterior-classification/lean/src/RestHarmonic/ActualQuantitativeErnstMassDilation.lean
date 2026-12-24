import integration_tod3.RestActualQuantitativeErnstComplex
import integration_tod3.RestActualUnitMassNormalizedTwist

/-! Exact mass-unit transport of the fixed physical Ernst pair. This
passes the logarithmic rate through the same dilation used to identify
ADM mass, and differentiates that actual map rather than rescaling
separate jet variables. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function Tod4 RestNewton
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 15000000

theorem rest_actual_complex_fderiv_under_same_mass_dilation
    (f : SpaceModel→ℂ) (M : ℝ) (x : SpaceModel)
    (d : DifferentiableAt ℝ f (M • x)) :
    HasFDerivAt (fun y=>f (M • y)) (M • fderiv ℝ f (M • x)) x := by
  have L : HasFDerivAt (fun y : SpaceModel=>M • y) (M • ContinuousLinearMap.id ℝ SpaceModel) x :=
    (hasFDerivAt_id (𝕜:=ℝ) x).const_smul M
  convert d.hasFDerivAt.comp x L using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro v
  simp

theorem rest_actual_complex_critical_rate_survives_same_dilation
    (E Φ : SpaceModel→ℂ) (m M : ℝ) (β : ℂ) (K : ℝ)
    (M₀ : 0<M) (K₀ : 0≤K) (x : SpaceModel)
    (rx : 1≤‖x‖) (rMx : 1≤‖M • x‖)
    (Ed : DifferentiableAt ℝ E (M • x)) (Φd : DifferentiableAt ℝ Φ (M • x))
    (h : restActualComplexCriticalFirstAt E Φ m β K (M • x)) :
    let E₁ := fun y=>E (M • y)
    let Φ₁ := fun y=>Φ (M • y)
    DifferentiableAt ℝ E₁ x ∧ DifferentiableAt ℝ Φ₁ x ∧
    restActualComplexCriticalFirstAt E₁ Φ₁ (m/M) (β/(M:ℂ))
      (K*(1+|Real.log M|)/M^2) x := by
  intro E₁ Φ₁
  let r := ‖x‖
  let r₀ := ‖M • x‖
  let N := 1+|Real.log M|
  let k := K*N/M^2
  have rpos : 0<r := zero_lt_one.trans_le rx
  have r₀pos : 0<r₀ := zero_lt_one.trans_le rMx
  have norm0 : r₀=M*r := by unfold r₀ r; rw [norm_smul,Real.norm_eq_abs,abs_of_pos M₀]
  have lg : 1+Real.log r₀≤N*(1+Real.log r) := by
    rw [norm0,Real.log_mul M₀.ne' rpos.ne']
    unfold N
    nlinarith only [le_abs_self (Real.log M),mul_nonneg (abs_nonneg (Real.log M)) (Real.log_nonneg rx)]
  have p2 : K*((1+Real.log r₀)/r₀^2)≤k*((1+Real.log r)/r^2) := by
    refine (mul_le_mul_of_nonneg_left
      ((div_le_div_iff_of_pos_right (sq_pos_of_pos r₀pos)).2 lg) K₀).trans_eq ?_
    rw [norm0]
    unfold k
    field_simp [rpos.ne',M₀.ne']
  have p3 : M*(K*((1+Real.log r₀)/r₀^3))≤k*((1+Real.log r)/r^3) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((div_le_div_iff_of_pos_right (pow_pos r₀pos 3)).2 lg) K₀) M₀.le).trans_eq ?_
    rw [norm0]
    unfold k
    field_simp [rpos.ne',M₀.ne']
  have JE := rest_actual_complex_fderiv_under_same_mass_dilation E M x Ed
  have JΦ := rest_actual_complex_fderiv_under_same_mass_dilation Φ M x Φd
  have er : m/M/r=m/r₀ := by rw [norm0]; field_simp [rpos.ne',M₀.ne']
  have pr : β/(M:ℂ)/(r:ℂ)=β/(r₀:ℂ) := by
    rw [norm0,Complex.ofReal_mul]
    field_simp [Complex.ofReal_ne_zero.mpr rpos.ne',Complex.ofReal_ne_zero.mpr M₀.ne']
  refine ⟨JE.differentiableAt,JΦ.differentiableAt,?_⟩
  change ‖E (M • x)-1+(m/M/r:ℝ)‖≤k*((1+Real.log r)/r^2) ∧
    ‖Φ (M • x)-(β/(M:ℂ))/(r:ℂ)‖≤k*((1+Real.log r)/r^2) ∧ _
  rw [er,pr]
  refine ⟨h.1.trans p2,h.2.1.trans p2,fun i=>?_⟩
  have Q (i : Ix3) : (M • x) i=M*x i := rfl
  have u : r^(-3:ℝ)*x i=M*(M*(r₀^(-3:ℝ)*(M • x) i)) := by
    rw [Q,norm0,Real.rpow_neg rpos.le,Real.rpow_neg (mul_pos M₀ rpos).le,Real.rpow_ofNat,Real.rpow_ofNat]
    field_simp [rpos.ne',M₀.ne']
  have mangle : m/M*r^(-3:ℝ)*x i=M*(m*r₀^(-3:ℝ)*(M • x) i) := by
    rw [mul_assoc (m/M),u]
    field_simp [M₀.ne']
  have bangle : β/(M:ℂ)*(r^(-3:ℝ)*x i:ℝ)=
      (M:ℂ)*(β*(r₀^(-3:ℝ)*(M • x) i:ℝ)) := by
    rw [u,Complex.ofReal_mul,Complex.ofReal_mul]
    field_simp [Complex.ofReal_ne_zero.mpr M₀.ne']
  change ‖(fderiv ℝ E₁ x) (endUnitAxis i)-(m/M*r^(-3:ℝ)*x i:ℝ)‖≤k*((1+Real.log r)/r^3) ∧
    ‖(fderiv ℝ Φ₁ x) (endUnitAxis i)+β/(M:ℂ)*(r^(-3:ℝ)*x i:ℝ)‖≤k*((1+Real.log r)/r^3)
  rw [JE.fderiv,JΦ.fderiv,mangle,bangle]
  simp only [smul_apply,Complex.real_smul,Complex.ofReal_mul,←mul_sub,←mul_add,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos M₀]
  constructor
  · simpa only [Complex.ofReal_mul] using (mul_le_mul_of_nonneg_left (h.2.2 i).1 M₀.le).trans p3
  · simpa only [Complex.ofReal_mul] using (mul_le_mul_of_nonneg_left (h.2.2 i).2 M₀.le).trans p3

theorem rest_actual_same_unit_Ernst_complex_log_first
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S) (Q : RestActualNormalizedTwistOnChart C τ)
    (tail : ∀ x : SpaceModel,S<‖x‖ → restTimeWrittenSlice τ x∈V)
    (M : ℝ) (M₀ : 0<M) (mass : L.coefficient (.inl (0,0))=2*M) :
    let C₁ := C.toActualMassUnits M M₀
    let T₁ := Q.toActualMassUnits M M₀
    let E := fun y=>C₁.ernst T₁.ψ (restTimeWrittenSlice (τ/M) y)
    let Φ := fun y=>C₁.complexPotential (restTimeWrittenSlice (τ/M) y)
    let β := ((L.coefficient (.inr false):ℂ)+Complex.I*(L.coefficient (.inr true):ℂ))/(M:ℂ)
    ∃ R≥1,∃ K≥0,∀ x : SpaceModel,R<‖x‖→
      DifferentiableAt ℝ E x ∧ DifferentiableAt ℝ Φ x ∧
      restActualComplexCriticalFirstAt E Φ 2 β K x := by
  intro C₁ T₁ E Φ β
  let E₀ := fun y=>C.ernst Q.ψ (restTimeWrittenSlice τ y)
  let Φ₀ := fun y=>C.complexPotential (restTimeWrittenSlice τ y)
  let β₀ := (L.coefficient (.inr false):ℂ)+Complex.I*(L.coefficient (.inr true):ℂ)
  obtain ⟨R,R₁,K,K₀,H⟩ := rest_actual_original_Ernst_same_complex_critical_first L Q tail
  have turn (x : SpaceModel) (h : max (R/M) 1<‖x‖) : R<‖M • x‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos M₀,mul_comm M]
    exact (div_lt_iff₀ M₀).mp ((le_max_left _ _).trans_lt h)
  have Pe : E=(fun y=>E₀ (M • y)) := by
    funext y
    exact (rest_mass_actual_true_normalized_Ernst_Phi_reads_exact_same_fields Q M M₀
      (restTimeWrittenSlice (τ/M) y)).1.trans (congrArg (C.ernst Q.ψ)
        (rest_mass_actual_dilation_of_real_slice M τ M₀.ne' y))
  have PΦ : Φ=(fun y=>Φ₀ (M • y)) := by
    funext y
    exact (rest_mass_actual_true_normalized_Ernst_Phi_reads_exact_same_fields Q M M₀
      (restTimeWrittenSlice (τ/M) y)).2.trans (congrArg C.complexPotential
        (rest_mass_actual_dilation_of_real_slice M τ M₀.ne' y))
  refine ⟨max (R/M) 1,le_max_right _ _,K*(1+|Real.log M|)/M^2,by positivity,?_⟩
  intro x hx
  have h := turn x hx
  obtain ⟨Ed,Φd,B⟩ := H (M • x) h
  have J := rest_actual_complex_critical_rate_survives_same_dilation E₀ Φ₀
    (L.coefficient (.inl (0,0))) M β₀ K M₀ K₀ x
    (((le_max_right _ _).trans_lt hx).le) (R₁.trans h.le) Ed Φd B
  rw [mass,show 2*M/M=2 by field_simp [M₀.ne']] at J
  rwa [Pe,PΦ]

#print axioms rest_actual_complex_fderiv_under_same_mass_dilation
#print axioms rest_actual_complex_critical_rate_survives_same_dilation
#print axioms rest_actual_same_unit_Ernst_complex_log_first
end
end EMClassification.Tod3.RestHarmonic
