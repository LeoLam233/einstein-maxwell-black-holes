import CLASSIFICATION_TARGET_G_R2

/- The physical radial unit vector and area of the very same time cut are
combined before a large-radius limit is taken. The polar interval fixes the sign. -/
namespace EMClassification.KNParameters
noncomputable section
open Set
set_option autoImplicit false
set_option maxHeartbeats 750000

theorem actual_axial_model_positive_cut_density (p : KNParameters) (r θ : ℝ)
    (hr : max p.outerRadius (2*p.mass) < r) (hθ : θ ∈ Icc 0 Real.pi) :
    p.radialUnit r θ * p.orientedAreaDensity r θ =
      p.stationaryLapse r θ * (p.angularDenom r θ / p.sigmaPolar r θ) * Real.sin θ ∧
    0 < p.stationaryLapse r θ := by
  have hr₁ : p.outerRadius < r := (le_max_left _ _).trans_lt hr
  have hr₂ : 2*p.mass < r := (le_max_right _ _).trans_lt hr
  have rp : 0 < r := (mul_pos (by norm_num) p.mass_pos).trans hr₂
  have s : 0 < p.sigmaPolar r θ := add_pos_of_pos_of_nonneg (sq_pos_of_pos rp)
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hD : 0 < p.angularDenom r θ := p.angularDenom_pos hr₁ θ
  have dq : 0 ≤ p.qsq := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hd : 0 < p.delta r := by
    unfold delta
    nlinarith only [mul_pos rp (sub_pos.mpr hr₂),sq_nonneg p.spin,dq]
  have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
  have hp : 0 < p.stationaryLapse r θ := Real.sqrt_pos.mpr (div_pos (mul_pos s hd) hD)
  have hN : (p.stationaryLapse r θ)^2 = p.sigmaPolar r θ*p.delta r/p.angularDenom r θ :=
    Real.sq_sqrt (div_nonneg (mul_nonneg s.le hd.le) hD.le)
  have hU : (p.radialUnit r θ)^2 = p.delta r/p.sigmaPolar r θ := Real.sq_sqrt (div_nonneg hd.le s.le)
  have hA : (p.orientedAreaDensity r θ)^2 = p.angularDenom r θ*(Real.sin θ)^2 := by
    have b : p.sigmaPolar r θ * p.angularPhiPhi r θ = p.angularDenom r θ * (Real.sin θ)^2 := by
      unfold angularPhiPhi
      field_simp [s.ne']
    unfold orientedAreaDensity
    rw [b,Real.sq_sqrt (mul_nonneg hD.le (sq_nonneg _))]
  have a : 0 ≤ p.radialUnit r θ * p.orientedAreaDensity r θ :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have b : 0 ≤ p.stationaryLapse r θ*(p.angularDenom r θ/p.sigmaPolar r θ)*Real.sin θ :=
    mul_nonneg (mul_nonneg hp.le (div_nonneg hD.le s.le)) hsin
  have eq : (p.radialUnit r θ*p.orientedAreaDensity r θ)^2 =
      (p.stationaryLapse r θ*(p.angularDenom r θ/p.sigmaPolar r θ)*Real.sin θ)^2 := by
    rw [mul_pow,mul_pow,mul_pow,div_pow,hU,hA,hN]
    field_simp [s.ne',hD.ne']
  exact ⟨(Real.sqrt_sq a).symm.trans ((congrArg Real.sqrt eq).trans (Real.sqrt_sq b)),hp⟩

end
end EMClassification.KNParameters
#print axioms EMClassification.KNParameters.actual_axial_model_positive_cut_density
