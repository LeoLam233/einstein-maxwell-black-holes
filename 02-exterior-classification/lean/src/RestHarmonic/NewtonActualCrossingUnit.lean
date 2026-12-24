import integration_tod3.RestNewtonActualSupercriticalGradient

/-! Crossing from 2/3 to 1 rather than trying an endpoint
subcritical estimate. The source and its Coulomb coefficient
are the same actual written field's Laplacian. -/
namespace EMClassification.Tod3.RestNewton
open Set Filter MeasureTheory Metric Tod4
open scoped Topology ContDiff ENNReal
noncomputable section
set_option autoImplicit false

theorem actual_rest_same_field_crosses_to_unit_first_jet
    (W : SpaceModel→ℝ) (b C t A : ℝ) (init : actualRestInitialJets W b C)
    (t3 : 3<t) (t4 : t<4) (A0 : 0≤A)
    (Hs : ∀y,|graphCoreLaplacian W y|≤A*actualRestSourceWeight t y) :
    ∃ D≥0,actualRestInitialJets W 1 D := by
  let V := (volume : Measure SpaceModel).real (closedBall 0 1)
  let μ := actualRestCriticalCoefficient W
  let K (q L : ℝ) :=
    A*(L*(V+4*Real.pi/(4-t))+4*Real.pi*graphNewtonScale/(3-q)+8*Real.pi*graphNewtonScale/(t-3))
  let K₁ := K 1 (2*graphNewtonScale)
  let K₂ := K 2 (32*graphNewtonScale)
  have V0 : 0≤V := ENNReal.toReal_nonneg
  have κ : 0≤graphNewtonScale := by unfold graphNewtonScale; positivity
  have K10 : 0≤K₁ := by dsimp [K₁,K]; positivity
  have K20 : 0≤K₂ := by dsimp [K₂,K]; positivity
  rcases init with ⟨b0,C0,hw,w0,d0⟩
  let D := 4*C+|μ|+2*K₁+4*K₂
  have D0 : 0≤D := by unfold D; positivity
  refine ⟨D,D0,zero_lt_one,D0,hw,?_,?_⟩
  · intro x r1
    by_cases r2 : 2≤‖x‖
    · have rx : 0<‖x‖ := zero_lt_one.trans_le r1
      have r1' : 1≤‖x‖/2 := by linarith only [r2]
      obtain ⟨P,_⟩ := actual_rest_same_field_supercritical_first_jet W b C t A
        ⟨b0,C0,hw,w0,d0⟩ t3 t4 A0 Hs x r2
      have R := actual_rest_supercritical_price_power 1 t graphNewtonScale (2*graphNewtonScale) A ‖x‖
        zero_lt_one (by norm_num) t3 t4 κ (by positivity) A0 r2
      have R' : (‖x‖/2)^(3-1-t:ℝ)≤2*‖x‖^(-1:ℝ) := calc
        _≤(‖x‖/2)^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_le r1' (by linarith only [t3])
        _=_ := by rw [Real.rpow_neg_one,Real.rpow_neg_one]; field_simp
      have G : |W x-μ*‖x‖⁻¹|≤K₁*(2*‖x‖^(-1:ℝ)) :=
        (P.trans R).trans (mul_le_mul_of_nonneg_left R' K10)
      calc
        |W x|≤|W x-μ*‖x‖⁻¹|+|μ*‖x‖⁻¹| := by
          simpa only [sub_add_cancel] using abs_add_le (W x-μ*‖x‖⁻¹) (μ*‖x‖⁻¹)
        _≤K₁*(2*‖x‖^(-1:ℝ))+|μ| *‖x‖^(-1:ℝ) := by
          have J : |μ*‖x‖⁻¹|=|μ| * ‖x‖^(-1:ℝ) := by
            rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr rx.le),Real.rpow_neg_one]
          rw [J]
          exact add_le_add G (le_refl _)
        _≤D*‖x‖^(-1:ℝ) := by
          have H := mul_le_mul_of_nonneg_right
            (show |μ|+2*K₁≤D by unfold D; linarith only [C0,K20])
            (Real.rpow_nonneg rx.le (-1))
          linarith only [H]
    · have W1 : ‖x‖^(-b)≤1 := Real.rpow_le_one_of_one_le_of_nonpos r1 (neg_nonpos.mpr b0.le)
      have P := (w0 x r1).trans (mul_le_mul_of_nonneg_left W1 C0)
      rw [mul_one] at P
      rw [Real.rpow_neg_one,←div_eq_mul_inv]
      apply P.trans
      apply (le_div_iff₀ (zero_lt_one.trans_le r1)).mpr
      have T : C*‖x‖≤C*2 := mul_le_mul_of_nonneg_left (le_of_not_ge r2) C0
      unfold D
      linarith only [T,C0,K10,K20,abs_nonneg μ]
  · intro x r1 i
    have rx : 0<‖x‖ := zero_lt_one.trans_le r1
    have power : ‖x‖^(-1-1:ℝ)=(‖x‖^2)⁻¹ := by
      rw [show (-1-1:ℝ)= -(↑(2:ℕ):ℝ) by norm_num,Real.rpow_neg rx.le,Real.rpow_natCast]
    by_cases r2 : 2≤‖x‖
    · have r1' : 1≤‖x‖/2 := by linarith only [r2]
      obtain ⟨_,P⟩ := actual_rest_same_field_supercritical_first_jet W b C t A
        ⟨b0,C0,hw,w0,d0⟩ t3 t4 A0 Hs x r2
      have R := actual_rest_supercritical_price_power 2 t graphNewtonScale (32*graphNewtonScale) A ‖x‖
        (by norm_num) (by norm_num) t3 t4 κ (by positivity) A0 r2
      have R' : (‖x‖/2)^(3-2-t:ℝ)≤4*‖x‖^(-1-1:ℝ) := calc
        _≤(‖x‖/2)^(-1-1:ℝ) := Real.rpow_le_rpow_of_exponent_le r1' (by linarith only [t3])
        _=_ := by
          rw [power,show (-1-1:ℝ)= -(↑(2:ℕ):ℝ) by norm_num,
            Real.rpow_neg (half_pos rx).le,Real.rpow_natCast]
          field_simp
          norm_num
      have G : |graphDir (endUnitAxis i) W x+μ*‖x‖^(-3:ℝ)*x i|≤K₂*(4*‖x‖^(-1-1:ℝ)) :=
        ((P i).trans R).trans (mul_le_mul_of_nonneg_left R' K20)
      have F : |μ*‖x‖^(-3:ℝ)*x i|≤|μ| *‖x‖^(-1-1:ℝ) := by
        rw [abs_mul,abs_mul,abs_of_nonneg (Real.rpow_nonneg rx.le _)]
        refine (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x i) (by positivity)).trans_eq ?_
        have E : ‖x‖^(-3:ℝ)*‖x‖=‖x‖^(-1-1:ℝ) := by
          calc
            _=‖x‖^(-3:ℝ)*‖x‖^(1:ℝ) := by rw [Real.rpow_one]
            _=_ := by rw [←Real.rpow_add rx]; norm_num
        rw [mul_assoc,E]
      let d := graphDir (endUnitAxis i) W x
      let k := μ*‖x‖^(-3:ℝ)*x i
      calc
        |d|≤|d+k|+|k| := by simpa only [add_neg_cancel_right,abs_neg] using abs_add_le (d+k) (-k)
        _≤K₂*(4*‖x‖^(-1-1:ℝ))+|μ| *‖x‖^(-1-1:ℝ) := add_le_add G F
        _≤D*‖x‖^(-1-1:ℝ) := by
          have H := mul_le_mul_of_nonneg_right
            (show |μ|+4*K₂≤D by unfold D; linarith only [C0,K10])
            (Real.rpow_nonneg rx.le (-1-1))
          linarith only [H]
    · have W1 : ‖x‖^(-b-1)≤1 := Real.rpow_le_one_of_one_le_of_nonpos r1 (by linarith only [b0])
      have P := (d0 x r1 i).trans (mul_le_mul_of_nonneg_left W1 C0)
      rw [mul_one] at P
      rw [power,←div_eq_mul_inv]
      apply P.trans
      apply (le_div_iff₀ (sq_pos_of_pos rx)).mpr
      have Z : ‖x‖^2≤4 := by nlinarith only [norm_nonneg x,le_of_not_ge r2,mul_nonneg (sub_nonneg.mpr (le_of_not_ge r2)) (show 0≤2+‖x‖ by positivity)]
      have T : C*‖x‖^2≤C*4 := mul_le_mul_of_nonneg_left Z C0
      unfold D
      linarith only [T,K10,K20,abs_nonneg μ]

#print axioms actual_rest_same_field_crosses_to_unit_first_jet
end
end EMClassification.Tod3.RestNewton