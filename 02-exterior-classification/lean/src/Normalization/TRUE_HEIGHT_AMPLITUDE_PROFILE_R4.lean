import TOD2_NORM_HEIGHT_TRANSVERSE_TRUE_WEIGHTS_R2
import TOD2_NORM_SCALED_SMOOTH_HEIGHT_STRIP_R5

/-! Apply the same horizontal integral price to every prefix
of the actual radial path, not only its terminal point.  This
lets the globally defined saturated solve reenter the physical
strip on the whole path. -/
namespace EMClassification
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section
set_option maxRecDepth 4150
set_option maxHeartbeats 1900000

theorem norm_true_height_prefix_radial_amplitude
    (Z δ t : ℝ) (z : 0<Z) (d : 0<δ) (d₁ : δ<1) (t0 : 0≤t) (x : NormPlane) :
    (∫s in (0:ℝ)..t,normOriginalPlanarRadius x*(normTransverseRadius Z (s • x))^(-δ:ℝ))≤
      (normTransverseRadius Z (t • x))^(1-δ:ℝ)/(1-δ) := by
  let ρ := normOriginalPlanarRadius x
  let ρt := normOriginalPlanarRadius (t • x)
  let R := normTransverseRadius Z (t • x)
  let F := fun s:ℝ=>(normTransverseRadius Z (s • x))^(-δ:ℝ)
  have R0 : 0<R := norm_transverse_radius_positive Z z (t • x)
  have b : 0<1-δ := sub_pos.mpr d₁
  have tρ : ρt=t*ρ := norm_original_planar_radius_scale x t t0
  have ρR : ρt≤R := by
    unfold ρt R normOriginalPlanarRadius normTransverseRadius
    apply Real.sqrt_le_sqrt
    nlinarith only [sq_nonneg Z]
  by_cases tz : t=0
  · rw [tz,intervalIntegral.integral_same]
    exact div_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) b.le
  have changeRadial (s : ℝ) : F (t*s)=(normTransverseRadius Z (s • (t • x)))^(-δ:ℝ) := by
    unfold F
    rw [smul_smul,mul_comm s t]
  have C : (∫s in (0:ℝ)..t,ρ*F s)=(∫s in (0:ℝ)..1,ρt*F (t*s)) := by
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (f:=F) (a:=0) (b:=1) tz,
      mul_zero,mul_one,smul_eq_mul,tρ]
    field_simp [tz]
  rw [C]
  simp_rw [changeRadial]
  rw [intervalIntegral.integral_const_mul]
  have u := norm_height_true_horizontal_radial_price Z δ z d d₁ (t • x)
  have ρ0 : 0≤ρt := Real.sqrt_nonneg _
  refine (mul_le_mul_of_nonneg_left u ρ0).trans ?_
  change ρt*(R^(-δ:ℝ)/(1-δ))≤R^(1-δ:ℝ)/(1-δ)
  rw [←mul_div_assoc,div_le_div_iff_of_pos_right b]
  have h := mul_le_mul_of_nonneg_right ρR (Real.rpow_nonneg R0.le (-δ))
  refine h.trans_eq ?_
  calc
    R*R^(-δ:ℝ)=R^(1:ℝ)*R^(-δ:ℝ) := by rw [Real.rpow_one]
    _=R^(1-δ:ℝ) := by rw [←Real.rpow_add R0,sub_eq_add_neg]

theorem norm_true_height_prefix_reenters_real_strip
    (Z δ K t : ℝ) (z : 0<Z) (d : 0<δ) (d₁ : δ<1) (t0 : 0≤t) (k0 : 0≤K)
    (small : (K/(1-δ))*Z^(-δ:ℝ)≤1/4) (x : NormPlane) (Y : ℝ→ℝ)
    (amplitude : |Y t|≤K*
      (∫s in (0:ℝ)..t,normOriginalPlanarRadius x*(normTransverseRadius Z (s • x))^(-δ:ℝ))) :
    |Y t|≤normTransverseRadius Z (t • x)/4 ∧
    RadialLiftIVP.normSmoothScaledHeight (normTransverseRadius Z (t • x)) (Y t)=Y t := by
  let R := normTransverseRadius Z (t • x)
  have rp : 0<R := norm_transverse_radius_positive Z z (t • x)
  have L : Z≤R := by
    unfold R normTransverseRadius
    conv_lhs => rw [←Real.sqrt_sq z.le]
    exact Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg (t • x).1,sq_nonneg (t • x).2])
  have q := mul_le_mul_of_nonneg_left (norm_true_height_prefix_radial_amplitude Z δ t z d d₁ t0 x) k0
  have dR : R^(-δ:ℝ)≤Z^(-δ:ℝ) := Real.rpow_le_rpow_of_nonpos z L (by linarith only [d])
  have e : K*(R^(1-δ:ℝ)/(1-δ))=R*((K/(1-δ))*R^(-δ:ℝ)) := by
    rw [sub_eq_add_neg,Real.rpow_add rp,Real.rpow_one]
    ring
  have P := amplitude.trans q
  change |Y t|≤K*(R^(1-δ:ℝ)/(1-δ)) at P
  rw [e] at P
  have s := mul_le_mul_of_nonneg_left dR (div_nonneg k0 (sub_pos.mpr d₁).le)
  have result : |Y t|≤R/4 :=
    P.trans ((mul_le_mul_of_nonneg_left (s.trans small) rp.le).trans_eq (by ring))
  exact ⟨result,RadialLiftIVP.norm_smooth_scaledHeight_unchanged_when_physical R _ rp result⟩

end
end EMClassification
#print axioms EMClassification.norm_true_height_prefix_radial_amplitude
#print axioms EMClassification.norm_true_height_prefix_reenters_real_strip

