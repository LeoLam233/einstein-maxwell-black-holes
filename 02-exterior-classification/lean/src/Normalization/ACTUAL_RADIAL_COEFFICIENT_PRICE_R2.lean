import TOD2_NORM_ACTUAL_RADIAL_DIVERGENCE_R5

/-! The original radial coefficient and radial change of that
coefficient have the exact R^-2 scale, uniformly in height.
The origin formula is the removable physical extension. -/
namespace EMClassification
open Set Filter Function
open scoped Topology
noncomputable section
set_option maxRecDepth 4210
set_option maxHeartbeats 1820000

theorem norm_original_radial_coefficient_uniform_price
    (Z δ u : ℝ) (hZ : 0<Z) (δ0 : 0≤δ) (δ1 : δ≤2) (hu : 0≤u) :
    let a := normActualRadialCoefficient Z δ
    0≤a u ∧ a u≤(Z^2+u)⁻¹ ∧
      (0<u→DifferentiableAt ℝ a u ∧
        u*|deriv (normNullRadialCoefficient Z δ) u|≤2*(Z^2+u)⁻¹) := by
  intro a
  rcases eq_or_lt_of_le hu with h|h
  · subst u
    have e : a 0=δ/(2*Z^2) := norm_actual_radial_center_coefficient Z δ hZ
    have zz : 0<Z^2 := sq_pos_of_pos hZ
    rw [e,add_zero]
    refine ⟨by positivity,?_ ,fun n=>False.elim ((lt_irrefl _ n))⟩
    apply (div_le_iff₀ (mul_pos (by norm_num) zz)).2
    have q : (Z^2)⁻¹*(2*Z^2)=2 := by field_simp [zz.ne']
    exact δ1.trans_eq q.symm
  · have e : a u=normNullRadialCoefficient Z δ u :=
      norm_actual_radial_coefficient_eq_offzero Z δ u h.ne'
    rw [e]
    obtain ⟨a0,a1⟩ := norm_null_radial_coefficient_price hZ δ0 δ1 h
    refine ⟨a0,a1,fun _=>?_⟩
    have d := norm_null_radial_first_derivative_book (δ:=δ) hZ h
    have same : a=ᶠ[𝓝 u] normNullRadialCoefficient Z δ := by
      filter_upwards [isOpen_Ioi.mem_nhds h] with y hy
      exact norm_actual_radial_coefficient_eq_offzero Z δ y (ne_of_gt hy)
    refine ⟨d.1.congr_of_eventuallyEq same,?_⟩
    let v := 1+u/Z^2
    let H := δ/(2*Z^2)*v^(-δ/2-1)
    have Q : u*deriv (normNullRadialCoefficient Z δ) u=H-normNullRadialCoefficient Z δ u := d.2.2
    have zz : 0<Z^2 := sq_pos_of_pos hZ
    have v₁ : 1≤v := by unfold v;have z:=div_nonneg h.le zz.le;linarith only [z]
    have v₀ : 0<v := zero_lt_one.trans_le v₁
    have H0 : 0≤H := by unfold H;positivity
    have V : v^(-δ/2-1:ℝ)≤v⁻¹ := by
      rw [←Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le v₁ (by linarith only [δ0])
    have k : δ/(2*Z^2)≤(Z^2)⁻¹ := by
      apply (div_le_iff₀ (mul_pos (by norm_num) zz)).2
      have E : (Z^2)⁻¹*(2*Z^2)=2 := by field_simp [zz.ne']
      exact δ1.trans_eq E.symm
    have H1 : H≤(Z^2+u)⁻¹ := by
      calc
        H≤(Z^2)⁻¹*v⁻¹ := mul_le_mul k V (Real.rpow_nonneg v₀.le _) (inv_nonneg.mpr zz.le)
        _=(Z^2+u)⁻¹ := by
          rw [←mul_inv]
          congr 1
          unfold v
          field_simp [zz.ne']
    calc
      u*|deriv (normNullRadialCoefficient Z δ) u|=|u*deriv (normNullRadialCoefficient Z δ) u| := by
        rw [abs_mul,abs_of_pos h]
      _=|H-normNullRadialCoefficient Z δ u| := congrArg abs Q
      _≤2*(Z^2+u)⁻¹ := (abs_sub _ _).trans
        (by rw [abs_of_nonneg H0,abs_of_nonneg a0];linarith only [H1,a1])

end
end EMClassification
#print axioms EMClassification.norm_original_radial_coefficient_uniform_price

