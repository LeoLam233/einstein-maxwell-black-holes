import integration_tod3.RestActualQuantitativePhysicalLog
import integration_tod3.RestActualPhysicalErnstEndRead
import integration_tod3.RestActualErnstFarCartesianSlots

/-! Quantitative version of the original real Ernst first rows.
The two potential squares are genuinely subleading in the same
written cut, by the critical W budgets; the twist log is from the
normalized primitive of the same Komar-Maxwell one-form. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function Metric Tod4 RestNewton
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 14000000

theorem rest_actual_log_first_jet_implies_pure_first_bounds
    (r a d z μ K : ℝ) (r₁ : 1≤r) (K₀ : 0≤K) (zb : |z|≤r)
    (B : |a-μ*r⁻¹|≤K*((1+Real.log r)/r^2))
    (D : |d+μ*r^(-3:ℝ)*z|≤K*((1+Real.log r)/r^3)) :
    |a|≤(|μ|+K)/r ∧ |d|≤(|μ|+K)/r^2 := by
  have r₀ : 0<r := zero_lt_one.trans_le r₁
  have L : 1+Real.log r≤r := by linarith only [Real.log_le_sub_one_of_pos r₀]
  have log2 : (1+Real.log r)/r^2≤r⁻¹ := by
    apply (div_le_iff₀ (sq_pos_of_pos r₀)).2
    convert L using 1
    field_simp [r₀.ne']
  have log3 : (1+Real.log r)/r^3≤(r^2)⁻¹ := by
    apply (div_le_iff₀ (pow_pos r₀ 3)).2
    convert L using 1
    field_simp [r₀.ne']
  have A := abs_add_le (a-μ*r⁻¹) (μ*r⁻¹)
  rw [sub_add_cancel,abs_mul,abs_inv,abs_of_pos r₀] at A
  have X := abs_sub (d+μ*r^(-3:ℝ)*z) (μ*r^(-3:ℝ)*z)
  rw [add_sub_cancel_right,abs_mul,abs_mul,abs_of_nonneg (Real.rpow_nonneg r₀.le _),
    Real.rpow_neg r₀.le,Real.rpow_ofNat] at X
  have Z : |μ| * (r^3)⁻¹*|z|≤|μ| * (r^2)⁻¹ := by
    refine (mul_le_mul_of_nonneg_left zb (by positivity : 0≤|μ| * (r^3)⁻¹)).trans_eq ?_
    field_simp [r₀.ne']
  constructor
  · have J := mul_le_mul_of_nonneg_left log2 K₀
    rw [div_eq_mul_inv,add_mul]
    linarith only [A,B,J]
  · have J := mul_le_mul_of_nonneg_left log3 K₀
    rw [div_eq_mul_inv,add_mul]
    rw [Real.rpow_neg r₀.le,Real.rpow_ofNat] at D
    linarith only [X,D,J,Z]

theorem rest_actual_quadratic_values_and_first_cost
    (r A a d : ℝ) (r₀ : 0<r) (A₀ : 0≤A)
    (x : |a|≤A/r) (y : |d|≤A/r^2) :
    |a^2|≤A^2/r^2 ∧ |2*a*d|≤2*A^2/r^3 := by
  have Q := pow_le_pow_left₀ (abs_nonneg _) x 2
  rw [sq_abs,div_pow] at Q
  refine ⟨by simpa only [abs_of_nonneg (sq_nonneg a)] using Q,?_⟩
  rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),mul_assoc]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul x y (abs_nonneg _) (div_nonneg A₀ r₀.le))
    (by norm_num : (0:ℝ)≤2)).trans_eq ?_
  field_simp [r₀.ne']

theorem rest_actual_original_Ernst_real_first_true_log_rate
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S) (Q : RestActualNormalizedTwistOnChart C τ)
    (tail : ∀ y : SpaceModel,S<‖y‖ → restTimeWrittenSlice τ y∈V) :
    let A := fun y=>C.ernst Q.ψ (restTimeWrittenSlice τ y)
    ∃ R K : ℝ,0≤K ∧ ∀ x : SpaceModel,R<‖x‖→∀ i : Ix3,
      |graphDir (endUnitAxis i) (fun y=>(A y).re) x-
        L.coefficient (.inl (0,0))*‖x‖^(-3:ℝ)*x i|≤K*((1+Real.log ‖x‖)/‖x‖^3) := by
  intro A
  let g := C.state τ (.inl (0,0))
  let a := C.state τ (.inr false)
  let b := C.state τ (.inr true)
  obtain ⟨K,K₀,P⟩ := rest_actual_true_critical_log_zeroth_first_uniform L
  let C₁ := |L.coefficient (.inr false)|+K
  let C₂ := |L.coefficient (.inr true)|+K
  have C₁₀ : 0≤C₁ := add_nonneg (abs_nonneg _) K₀
  have C₂₀ : 0≤C₂ := add_nonneg (abs_nonneg _) K₀
  refine ⟨max S (max (2*L.radius) 2),K+2*C₁^2+2*C₂^2,by positivity,?_⟩
  intro x hx i
  let r := ‖x‖
  let e := endUnitAxis i
  have r₁ : 1≤r := (by norm_num : (1:ℝ)≤2).trans
    ((le_trans (le_max_right (2*L.radius) 2) (le_max_right S _)).trans hx.le)
  have r₀ : 0<r := zero_lt_one.trans_le r₁
  have price (k : RestPhysicalComponent) := P x ((le_max_right _ _).trans_lt hx) k
  have z₀ : restTimeWrittenSlice τ x∈V := tail x ((le_max_left _ _).trans_lt hx)
  have vd (k : RestPhysicalComponent) : DifferentiableAt ℝ (C.state τ k) x := by
    let U := restTimeWrittenSlice τ ⁻¹' V
    have HO : IsOpen U := C.isOpen.preimage (continuous_iff_continuousAt.mpr fun y=>
      (rest_time_written_slice_hasFDerivAt τ y).continuousAt)
    have hs : ContDiffOn ℝ ∞ (C.state τ k) U :=
      rest_original_stationary_state_smooth C τ k U (fun _ h=>h)
    exact ((hs x z₀).contDiffAt (HO.mem_nhds z₀)).differentiableAt (by simp)
  have zB : |x i|≤r := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  have A₁ := rest_actual_log_first_jet_implies_pure_first_bounds r (a x) (graphDir e a x) (x i)
    (L.coefficient (.inr false)) K r₁ K₀ zB (price (.inr false)).1 ((price (.inr false)).2 i)
  have A₂ := rest_actual_log_first_jet_implies_pure_first_bounds r (b x) (graphDir e b x) (x i)
    (L.coefficient (.inr true)) K r₁ K₀ zB (price (.inr true)).1 ((price (.inr true)).2 i)
  have Aeq : (fun v=>(A v).re)=(fun v=>(1-g v)-(a v)^2-(b v)^2) := by
    funext v
    unfold A RestActualStationaryChart.ernst
    simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.ofReal_im,
      zero_mul,mul_zero,sub_zero,add_zero]
    simp [g,a,b,RestActualStationaryChart.state,RestActualStationaryChart.potential,
      originalRestFlatMetric,Matrix.diagonal_apply]
  have D := ((((vd (.inl (0,0))).hasFDerivAt.const_sub (1:ℝ)).sub
    ((vd (.inr false)).hasFDerivAt.pow 2)).sub ((vd (.inr true)).hasFDerivAt.pow 2)).fderiv
  have H : graphDir e (fun v=>(A v).re) x=
        -graphDir e g x-2*a x*graphDir e a x-2*b x*graphDir e b x := by
    unfold graphDir
    change fderiv ℝ (fun v=>1-g v-(a v)^2-(b v)^2) x=_ at D
    rw [Aeq,D]
    simp [g,a,b]
  rw [H,show -graphDir e g x-2*a x*graphDir e a x-2*b x*graphDir e b x-
      L.coefficient (.inl (0,0))*r^(-3:ℝ)*x i=
      -(graphDir e g x+L.coefficient (.inl (0,0))*r^(-3:ℝ)*x i)-
      2*a x*graphDir e a x-2*b x*graphDir e b x by ring]
  have scale (V : ℝ) (vp : 0≤V) : V/r^3≤V*((1+Real.log r)/r^3) := by
    rw [←mul_div_assoc]
    exact (div_le_div_iff_of_pos_right (pow_pos r₀ 3)).mpr (by nlinarith only [mul_nonneg vp (Real.log_nonneg r₁)])
  have Z : 1/r^3≤(1+Real.log r)/r^3 :=
    (div_le_div_iff_of_pos_right (pow_pos r₀ 3)).mpr (by linarith only [Real.log_nonneg r₁])
  have c₁ : |2*a x*graphDir e a x|≤(2*C₁^2)*((1+Real.log r)/r^3) :=
    (rest_actual_quadratic_values_and_first_cost r C₁ (a x) (graphDir e a x) r₀ C₁₀ A₁.1 A₁.2).2.trans
      (scale (2*C₁^2) (by positivity))
  have c₂ : |2*b x*graphDir e b x|≤(2*C₂^2)*((1+Real.log r)/r^3) :=
    (rest_actual_quadratic_values_and_first_cost r C₂ (b x) (graphDir e b x) r₀ C₂₀ A₂.1 A₂.2).2.trans
      (scale (2*C₂^2) (by positivity))
  have F := abs_sub (-(graphDir e g x+L.coefficient (.inl (0,0))*r^(-3:ℝ)*x i))
    (2*a x*graphDir e a x)
  rw [abs_neg] at F
  have T := (price (.inl (0,0))).2 i
  change |graphDir e g x+L.coefficient (.inl (0,0))*r^(-3:ℝ)*x i|≤_ at T
  refine (abs_sub _ _).trans ?_
  linarith only [F,T,c₁,c₂]

#print axioms rest_actual_log_first_jet_implies_pure_first_bounds
#print axioms rest_actual_quadratic_values_and_first_cost
#print axioms rest_actual_original_Ernst_real_first_true_log_rate
end
end EMClassification.Tod3.RestHarmonic