import TOD2_NORM_TRUE_HEIGHT_AMPLITUDE_PROFILE_R4

/-! Strict margin in the unchanged part of the saturation,
needed when differentiating the physical endpoint at the
same returned height. -/
namespace EMClassification
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1800000

theorem norm_true_height_prefix_strictly_inside_real_strip
    (Z δ K t : ℝ) (z : 0<Z) (d : 0<δ) (d₁ : δ<1) (t0 : 0≤t) (k0 : 0≤K)
    (small : (K/(1-δ))*Z^(-δ:ℝ)≤1/8) (x : NormPlane) (Y : ℝ→ℝ)
    (amplitude : |Y t|≤K*
      (∫s in (0:ℝ)..t,normOriginalPlanarRadius x*(normTransverseRadius Z (s • x))^(-δ:ℝ))) :
    |Y t|<normTransverseRadius Z (t • x)/4 ∧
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
  have result : |Y t|≤R/8 :=
    P.trans ((mul_le_mul_of_nonneg_left (s.trans small) rp.le).trans_eq (by ring))
  have strict : |Y t|<R/4 := result.trans_lt (by linarith only [rp])
  exact ⟨strict,RadialLiftIVP.norm_smooth_scaledHeight_unchanged_when_physical R _ rp strict.le⟩

end
end EMClassification
#print axioms EMClassification.norm_true_height_prefix_strictly_inside_real_strip
