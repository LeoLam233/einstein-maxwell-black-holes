import TOD2_NORM_TRANSVERSE_PHYSICAL_WEIGHT_INTEGRABLE_R2

/-! Use one height Z for the entire original transverse plane.
The physical weight is controlled by powers of that same Z, not
by the center of an artificial chart window. -/
namespace EMClassification
noncomputable section
set_option maxRecDepth 3850
set_option maxHeartbeats 1300000

theorem norm_original_transverse_radius_covers_both_coordinates
    (Z : ℝ) (x : NormPlane) :
    |Z|≤normTransverseRadius Z x ∧ ‖x‖≤normTransverseRadius Z x := by
  let R := normTransverseRadius Z x
  have qr : R^2=Z^2+x.1^2+x.2^2 := Real.sq_sqrt (by positivity)
  have nR : 0≤R := Real.sqrt_nonneg _
  refine ⟨?_,?_⟩
  · nlinarith only [qr,sq_abs Z,abs_nonneg Z,nR,sq_nonneg x.1,sq_nonneg x.2]
  · rw [Prod.norm_def]
    apply max_le
    · rw [Real.norm_eq_abs]
      change |x.1|≤R
      nlinarith only [qr,sq_abs x.1,abs_nonneg x.1,nR,sq_nonneg Z,sq_nonneg x.2]
    · rw [Real.norm_eq_abs]
      change |x.2|≤R
      nlinarith only [qr,sq_abs x.2,abs_nonneg x.2,nR,sq_nonneg Z,sq_nonneg x.1]

theorem norm_original_transverse_all_plane_epsilon
    (Z δ : ℝ) (hZ : 0<Z) (hδ : 0<δ) (x : NormPlane) :
    let R := normTransverseRadius Z x
    let ε := Z^(-δ/2:ℝ)
    R^(-δ/2:ℝ)≤ε ∧ R^(-δ:ℝ)≤ε^2 := by
  intro R ε
  have rad : Z≤R := (le_abs_self _).trans (norm_original_transverse_radius_covers_both_coordinates Z x).1
  have J := Real.rpow_le_rpow_of_nonpos hZ rad (by linarith only [hδ] : -δ/2≤0)
  have H := Real.rpow_le_rpow_of_nonpos hZ rad (neg_nonpos.mpr hδ.le)
  have εsq : ε^2=Z^(-δ:ℝ) := by
    dsimp only [ε]
    rw [pow_two,←Real.rpow_add hZ]
    congr 1
    ring
  exact ⟨J,εsq.symm ▸ H⟩

theorem norm_original_transverse_lapse_over_radius
    (Z δ K : ℝ) (hZ : 0<Z) (hK : 0≤K) (x : NormPlane) (f : ℝ)
    (f0 : 0≤f) (size : f≤K*normTransverseRadius Z x^(-δ:ℝ)) :
    f/normTransverseRadius Z x ≤
      Real.sqrt K*(Real.sqrt f*normTransverseRadius Z x^(-1-δ/2:ℝ)) := by
  let R := normTransverseRadius Z x
  have r : 0<R := norm_transverse_physical_radius_pos Z hZ x
  have W : (Real.sqrt K*R^(-δ/2:ℝ))^2=K*R^(-δ:ℝ) := by
    rw [mul_pow,Real.sq_sqrt hK,pow_two,←Real.rpow_add r]
    congr 2
    ring
  have Q : Real.sqrt f≤Real.sqrt K*R^(-δ/2:ℝ) := by
    have h : 0≤Real.sqrt K*R^(-δ/2:ℝ) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg r.le _)
    rw [Real.sqrt_le_left h,W]
    exact size
  have L := mul_le_mul_of_nonneg_right Q (Real.sqrt_nonneg f)
  rw [←pow_two,Real.sq_sqrt f0] at L
  have B := div_le_div_of_nonneg_right L r.le
  change f/R≤_
  refine B.trans_eq ?_
  rw [div_eq_mul_inv,←Real.rpow_neg_one,show (-1-δ/2:ℝ)=(-δ/2)+(-1) by ring,Real.rpow_add r]
  ring

end
end EMClassification
#print axioms EMClassification.norm_original_transverse_all_plane_epsilon
#print axioms EMClassification.norm_original_transverse_lapse_over_radius

