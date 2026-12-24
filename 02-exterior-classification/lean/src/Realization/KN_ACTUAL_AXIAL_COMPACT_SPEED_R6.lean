import TOD2_REALIZATION_KN_ACTUAL_AXIAL_COMPLETE_SQUARE_R3

namespace EMClassification.KNConverse
noncomputable section
set_option autoImplicit false
local notation "S" => (Fin 3→ℝ)

theorem kn_true_shift_and_actual_ordinary_velocity_bounds
    (P:Parameters) (r dr:ℝ) (n v:S) (h:actualSphereSquare n=1) (hr:outer P<r)
    (causal:actualKNAmbientSphereSquare P r 1 dr n v≤0) :
    |dr|≤1 ∧ |dr|/(r-outer P)≤1/P.M ∧ ‖v‖≤3/P.M := by
  let s := actualAxisSquare n
  let B := azimuthB P r s
  let sigm := sigma P r s
  let del := radialDelta P r
  let ω := horizonShift P r s
  let Z := actualAzimuthSurplus P r s
  have hs : 0≤s := by unfold s actualAxisSquare; positivity
  have hs₁ : s≤1 := by unfold s actualAxisSquare; unfold actualSphereSquare at h; nlinarith only [h,sq_nonneg (n 2)]
  obtain ⟨r0,d0,sp,bp,dp⟩ := kn_original_bl_exterior_positivity_and_radial_cap P r s hr hs hs₁
  have S0 : 0<sigm := (sq_pos_of_pos r0).trans_le sp
  have B0 : 0<B := (pow_pos r0 4).trans_le bp
  have del0 : 0<del := d0
  have mr : P.M≤r := (kn_original_root_exact_and_nonnegative P r).2.2.trans hr.le
  have Z0 : 0≤Z := by
    unfold Z actualAzimuthSurplus
    apply mul_nonneg (sq_nonneg _)
    unfold radialA
    nlinarith only [dp, mul_nonneg (sq_nonneg P.spin) (sub_nonneg.mpr hs₁), sq_nonneg r, sq_nonneg P.spin]
  have weighted := mul_nonpos_of_nonneg_of_nonpos S0.le causal
  rw [kn_actual_axial_completed_without_pole_division P r 1 dr n v h hr] at weighted
  change -del*sigm^2/B*1^2+sigm^2/del*dr^2+
      sigm^2*actualSphereSquare (fun i=>v i-ω*1*actualAxisTangent n i)+
      Z*(smoothAzimuthSphereForm n v-ω*1*s)^2≤0 at weighted
  simp only [one_pow,mul_one,neg_mul,neg_div] at weighted
  let w : S := fun i=>v i-ω*actualAxisTangent n i
  have w0 : 0≤actualSphereSquare w := by unfold actualSphereSquare; positivity
  have radial : sigm^2/del*dr^2≤del*sigm^2/B := by
    change -(del*sigm^2/B)+sigm^2/del*dr^2+sigm^2*actualSphereSquare w+
        Z*(smoothAzimuthSphereForm n v-ω*s)^2≤0 at weighted
    linarith only [weighted,mul_nonneg (sq_nonneg sigm) w0,mul_nonneg Z0 (sq_nonneg (smoothAzimuthSphereForm n v-ω*s))]
  have θ : sigm^2*actualSphereSquare w≤del*sigm^2/B := by
    change -(del*sigm^2/B)+sigm^2/del*dr^2+sigm^2*actualSphereSquare w+
        Z*(smoothAzimuthSphereForm n v-ω*s)^2≤0 at weighted
    linarith only [weighted,mul_nonneg (div_nonneg (sq_nonneg sigm) del0.le) (sq_nonneg dr),
      mul_nonneg Z0 (sq_nonneg (smoothAzimuthSphereForm n v-ω*s))]
  have W : actualSphereSquare w≤del/B := by
    have cost : actualSphereSquare w*sigm^2≤(del/B)*sigm^2 := calc
      _≤del*sigm^2/B := by simpa only [mul_comm] using θ
      _=_ := by ring
    by_contra! n
    exact (not_lt_of_ge cost) (mul_lt_mul_of_pos_right n (sq_pos_of_pos S0))
  have rr : r^2≤Real.sqrt B := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (Real.sqrt_nonneg _)
    rw [←pow_mul,Real.sq_sqrt B0.le]
    exact bp
  have R : |dr|≤del/r^2 := by
    have d₂ : dr^2≤del^2/B := by
      have d := (le_div_iff₀ (div_pos (sq_pos_of_pos S0) del0)).2
        (by simpa only [mul_comm] using radial)
      refine d.trans_eq ?_
      field_simp [S0.ne',B0.ne',del0.ne']
    have q : |dr|≤del/Real.sqrt B := by
      have B₀ := Real.sqrt_pos.2 B0
      apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (div_nonneg del0.le B₀.le)
      rw [sq_abs,div_pow,Real.sq_sqrt B0.le]
      exact d₂
    exact q.trans (div_le_div_of_nonneg_left del0.le (sq_pos_of_pos r0) rr)
  refine ⟨R.trans ((div_le_iff₀ (sq_pos_of_pos r0)).2 (by simpa only [one_mul] using dp)),?_,?_⟩
  · obtain ⟨fac,ri,_⟩ := kn_original_root_exact_and_nonnegative P r
    refine (div_le_div_of_nonneg_right R (sub_nonneg.mpr hr.le)).trans ?_
    calc
      del/r^2/(r-outer P)=(r-innerRoot P)/r^2 := by
        dsimp [del]
        rw [fac]
        field_simp [r0.ne',(sub_pos.mpr hr).ne']
      _≤r/r^2 := div_le_div_of_nonneg_right (sub_le_self _ ri) (sq_nonneg _)
      _=1/r := by field_simp [r0.ne']
      _≤1/P.M := one_div_le_one_div_of_le P.mass_pos mr
  · have W₂ : actualSphereSquare w≤(1/r)^2 := W.trans (by
      apply (div_le_iff₀ B0).2
      rw [div_pow,one_pow,div_mul_eq_mul_div,one_mul]
      apply (le_div_iff₀ (sq_pos_of_pos r0)).2
      exact (mul_le_mul_of_nonneg_right dp (sq_nonneg r)).trans (by simpa only [←pow_add] using bp))
    have A0 : 0≤radialA P r-del := by
      unfold radialA
      linarith only [dp,sq_nonneg P.spin]
    have A2 : radialA P r-del≤2*r^2 := by
      have e := mul_le_mul_of_nonneg_right mr r0.le
      dsimp [del,radialDelta]
      nlinarith only [e,sq_nonneg P.charge]
    have a : |P.spin|≤r := by
      apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) r0.le
      rw [sq_abs]
      nlinarith only [P.subextreme,sq_nonneg P.charge,mul_nonneg (sub_nonneg.mpr mr) (add_nonneg P.mass_pos.le r0.le)]
    have O : |ω|≤2/r := by
      unfold ω horizonShift
      rw [abs_div,abs_mul,abs_of_nonneg A0,abs_of_pos B0]
      apply (div_le_iff₀ B0).2
      rw [show (2/r)*B=(2*B)/r by ring]
      apply (le_div_iff₀ r0).2
      have m := mul_le_mul a A2 A0 r0.le
      have m' := mul_le_mul_of_nonneg_right m r0.le
      have b := mul_le_mul_of_nonneg_left bp (show 0≤2 by norm_num)
      nlinarith only [m',b]
    have axis (i:Fin 3) : |actualAxisTangent n i|≤1 := by
      have z₀ : |n 0|≤1 := by
        apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) zero_le_one
        rw [sq_abs,one_pow]
        unfold actualSphereSquare at h
        nlinarith only [h,sq_nonneg (n 1),sq_nonneg (n 2)]
      have z₁ : |n 1|≤1 := by
        apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) zero_le_one
        rw [sq_abs,one_pow]
        unfold actualSphereSquare at h
        nlinarith only [h,sq_nonneg (n 0),sq_nonneg (n 2)]
      fin_cases i <;> simp [actualAxisTangent,z₀,z₁]
    have comp (i:Fin 3) : |w i|≤1/r := by
      apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (one_div_nonneg.mpr r0.le)
      rw [sq_abs]
      apply le_trans _ W₂
      unfold actualSphereSquare
      fin_cases i
      · change (w 0)^2≤(w 0)^2+(w 1)^2+(w 2)^2
        nlinarith only [sq_nonneg (w 1),sq_nonneg (w 2)]
      · change (w 1)^2≤(w 0)^2+(w 1)^2+(w 2)^2
        nlinarith only [sq_nonneg (w 0),sq_nonneg (w 2)]
      · change (w 2)^2≤(w 0)^2+(w 1)^2+(w 2)^2
        nlinarith only [sq_nonneg (w 0),sq_nonneg (w 1)]
    apply (pi_norm_le_iff_of_nonneg (div_nonneg (by norm_num : (0:ℝ)≤3) P.mass_pos.le)).2
    intro i
    rw [Real.norm_eq_abs,show v i=w i+ω*actualAxisTangent n i by unfold w;ring]
    calc
      _≤|w i|+|ω*actualAxisTangent n i| := abs_add_le _ _
      _≤1/r+2/r*1 := add_le_add (comp i)
        (by rw [abs_mul];exact mul_le_mul O (axis i) (abs_nonneg _) (div_nonneg (by norm_num) r0.le))
      _=3/r := by ring
      _≤3/P.M := div_le_div_of_nonneg_left (by norm_num) P.mass_pos mr

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_true_shift_and_actual_ordinary_velocity_bounds
