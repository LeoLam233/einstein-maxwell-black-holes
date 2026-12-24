import integration_tod3.RestActualQuantitativeErnstComplex
import integration_tod3.PairedFluxActualOuterQuantitativeErnstDivision

/-! Quantitative reciprocal and ratio on the very same unit-mass
physical chart. The angular coefficient is the true ordinary
Cartesian radial slot, not a limiting direction chosen separately. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function RestHarmonic RestNewton Tod4
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 20000000

theorem actual_outer_same_unit_critical_log_produces_P_C_rate
    (E Φ : SpaceModel→ℂ) (β : ℂ) (K : ℝ) (x : SpaceModel)
    (r₁ : 1≤‖x‖) (K₀ : 0≤K)
    (small : K*(1+Real.log ‖x‖)/‖x‖≤1/2)
    (Ed : DifferentiableAt ℝ E x) (Φd : DifferentiableAt ℝ Φ x)
    (rate : restActualComplexCriticalFirstAt E Φ 2 β K x) :
    let r := ‖x‖
    let η := K*(1+Real.log r)/r
    let U := actualWeakErnstU E
    let P := actualWeakErnstP E
    let C := actualWeakErnstC E Φ
    U x≠0 ∧
    ‖(P x+1)/(r:ℂ)-1‖≤2*η ∧ ‖C x-β‖≤2*(1+‖β‖)*η ∧
    ∀ i : Ix3,
      ‖(fderiv ℝ P x) (endUnitAxis i)-((x i/r:ℝ):ℂ)‖≤16*η ∧
      ‖(r:ℂ)*(fderiv ℝ C x) (endUnitAxis i)‖≤12*(1+‖β‖)*η := by
  intro r η U P C
  have rp : 0<r := zero_lt_one.trans_le r₁
  have rc : (r:ℂ)≠0 := Complex.ofReal_ne_zero.mpr rp.ne'
  have η0 : 0≤η := by
    unfold η
    have H : 0≤Real.log r := Real.log_nonneg r₁
    positivity
  let J : ℂ := (r:ℂ)*U x
  let Φr : ℂ := (r:ℂ)*Φ x
  have price (n : ℕ) (z : ℂ) (hz : ‖z‖≤K*((1+Real.log r)/r^(n+1))) :
      ‖(r:ℂ)^n*z‖≤η := by
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]
    refine (mul_le_mul_of_nonneg_left hz (pow_nonneg rp.le _)).trans_eq ?_
    unfold η
    rw [pow_succ]
    field_simp [rp.ne']
  have Jb : ‖J-1‖≤η := by
    have eq : J-1=(-1/2:ℂ)*((r:ℂ)^1*(E x-1+(2/r:ℝ))) := by
      unfold J U actualWeakErnstU
      push_cast
      field_simp [rc]
      ring
    rw [eq,norm_mul,show ‖(-1/2:ℂ)‖=1/2 by
      rw [norm_div,norm_neg,norm_one,show (2:ℂ)=(2:ℝ) by norm_num,Complex.norm_real,Real.norm_eq_abs]
      norm_num]
    exact (mul_le_mul_of_nonneg_left (price 1 _ rate.1) (by norm_num)).trans
      (by linarith only [η0])
  have Fb : ‖Φr-β‖≤η := by
    have eq : Φr-β=(r:ℂ)^1*(Φ x-β/(r:ℂ)) := by
      unfold Φr
      field_simp [rc]
    rw [eq]
    exact price 1 _ rate.2.1
  have J0 : J≠0 := by
    intro Z
    rw [Z,zero_sub,norm_neg,norm_one] at Jb
    change η≤1/2 at small
    linarith only [Jb,small]
  have U0 : U x≠0 := right_ne_zero_of_mul J0
  have Ud : DifferentiableAt ℝ U x := by
    have H : U=(fun y=>(2:ℝ)⁻¹ • ((1:ℂ)-E y)) := by
      funext y
      unfold U actualWeakErnstU
      rw [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_ofNat,div_eq_mul_inv,mul_comm]
    rw [H]
    exact (Ed.const_sub (1:ℂ)).const_smul ((2:ℝ)⁻¹)
  have Pd : DifferentiableAt ℝ P x := (Ud.inv U0).sub_const 1
  have Cd : DifferentiableAt ℝ C x := by
    change DifferentiableAt ℝ (fun y=>Φ y/U y) x
    simp only [div_eq_mul_inv]
    exact Φd.mul (Ud.inv U0)
  have pick (i : Ix3) :
      let e := endUnitAxis i
      let z := ((x i/r:ℝ):ℂ)
      let u := -(fderiv ℝ E x) e/2
      let φ := (fderiv ℝ Φ x) e
      ‖J⁻¹-1‖≤2*η ∧ ‖Φr/J-β‖≤2*(1+‖β‖)*η ∧
      ‖-(r:ℂ)^2*u/J^2-z‖≤16*η ∧
      ‖((r:ℂ)^2*φ-(Φr/J)*((r:ℂ)^2*u))/J‖≤12*(1+‖β‖)*η := by
    intro e z u φ
    have zB : ‖z‖≤1 := by
      unfold z
      rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos rp,div_le_iff₀ rp,one_mul]
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    have rcub : ((r^(-3:ℝ):ℝ):ℂ)=((r:ℂ)^3)⁻¹ := by
      rw [Real.rpow_neg rp.le,Real.rpow_ofNat,Complex.ofReal_inv,Complex.ofReal_pow]
    have ab : ‖(r:ℂ)^2*u+z‖≤η := by
      have eq : (r:ℂ)^2*u+z=(-1/2:ℂ)*((r:ℂ)^2*((fderiv ℝ E x) e-(2*r^(-3:ℝ)*x i:ℝ))) := by
        unfold u z
        push_cast
        rw [rcub]
        field_simp [rc]
        ring
      rw [eq,norm_mul,show ‖(-1/2:ℂ)‖=1/2 by
        rw [norm_div,norm_neg,norm_one,show (2:ℂ)=(2:ℝ) by norm_num,Complex.norm_real,Real.norm_eq_abs]
        norm_num]
      exact (mul_le_mul_of_nonneg_left (price 2 _ (rate.2.2 i).1) (by norm_num)).trans
        (by linarith only [η0])
    have bb : ‖(r:ℂ)^2*φ+β*z‖≤η := by
      have eq : (r:ℂ)^2*φ+β*z=(r:ℂ)^2*((fderiv ℝ Φ x) e+β*(r^(-3:ℝ)*x i:ℝ)) := by
        unfold φ z
        push_cast
        rw [rcub]
        field_simp [rc]
      rw [eq]
      exact price 2 _ (rate.2.2 i).2
    simpa only [neg_mul] using
      actual_outer_quantitative_P_C_values_and_same_first_errors J Φr ((r:ℂ)^2*u) ((r:ℂ)^2*φ) β z
        η η0 small Jb Fb ab bb zB
  have pv : (P x+1)/(r:ℂ)=J⁻¹ := by
    unfold P actualWeakErnstP J
    change ((U x)⁻¹-1+1)/(r:ℂ)=((r:ℂ)*U x)⁻¹
    rw [sub_add_cancel]
    field_simp [U0,rc]
  have cv : C x=Φr/J := by
    unfold C actualWeakErnstC J Φr
    change Φ x/U x=((r:ℂ)*Φ x)/((r:ℂ)*U x)
    field_simp [U0,rc]
  refine ⟨U0,?_ ,?_,fun i=>?_⟩
  · rw [pv]
    exact (pick 0).1
  · rw [cv]
    exact (pick 0).2.1
  · let e := endUnitAxis i
    let u := -(fderiv ℝ E x) e/2
    let φ := (fderiv ℝ Φ x) e
    let line (t : ℝ) := x+t • e
    have l0 : line 0=x := by simp [line]
    have uD : HasDerivAt (U ∘ line) u 0 := by
      have H := actual_outer_graphDir_of_complex_affine_line E x e Ed
      exact (H.const_sub (1:ℂ)).div_const 2
    have φD : HasDerivAt (Φ ∘ line) φ 0 :=
      actual_outer_graphDir_of_complex_affine_line Φ x e Φd
    have Z : (U ∘ line) 0≠0 := by simpa only [Function.comp_apply,l0] using U0
    obtain ⟨H,F⟩ := actual_outer_real_germ_derivatives_of_reciprocal_ratio (U ∘ line) (Φ ∘ line) u φ Z
      uD φD (uD.differentiableAt.inv Z)
    have HP := (actual_outer_graphDir_of_complex_affine_line P x e Pd).deriv
    have HC := (actual_outer_graphDir_of_complex_affine_line C x e Cd).deriv
    change deriv (fun τ=>((U ∘ line) τ)⁻¹-1) 0=(fderiv ℝ P x) e at HP
    change deriv (fun τ=>(Φ ∘ line) τ/(U ∘ line) τ) 0=(fderiv ℝ C x) e at HC
    simp only [Function.comp_apply,l0] at H F
    simp only [Function.comp_apply] at HP HC
    have PA : (fderiv ℝ P x) e= -(r:ℂ)^2*u/J^2 := by
      rw [←HP,H]
      unfold J
      field_simp [rc,U0]
    have CA : (r:ℂ)*(fderiv ℝ C x) e=((r:ℂ)^2*φ-(Φr/J)*((r:ℂ)^2*u))/J := by
      rw [←HC,F]
      unfold J Φr
      field_simp [rc,U0]
    change ‖(fderiv ℝ P x) e-(x i/r:ℝ)‖≤16*η ∧ ‖(r:ℂ)*(fderiv ℝ C x) e‖≤12*(1+‖β‖)*η
    rw [PA,CA]
    exact (pick i).2.2

#print axioms actual_outer_same_unit_critical_log_produces_P_C_rate
end
end EMClassification.Tod3.SwitchedFlux
