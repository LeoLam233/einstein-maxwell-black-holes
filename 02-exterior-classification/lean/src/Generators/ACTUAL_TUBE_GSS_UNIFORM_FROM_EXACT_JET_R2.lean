import TOD6_HORIZON_GENERATOR_TUBE_RADIAL_TAYLOR_R3

open Set
namespace EMClassification
noncomputable section

/-- The actual longitudinal slot estimate retains its exact
coefficient and the same signed radial coordinate. -/
theorem horizon_original_tube_gss_uniform_from_exact_radial_jet
    (f d D : ℝ → ℝ) (R C a κ : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hf : ContinuousOn f (Icc 0 R)) (hd : ContinuousOn d (Icc 0 R))
    (hD : ContinuousOn D (Icc 0 R))
    (hfd : ∀ s ∈ Ioo (0:ℝ) R, HasDerivAt f (d s) s)
    (hdd : ∀ s ∈ Ioo (0:ℝ) R, HasDerivAt d (D s) s)
    (hBound : ∀ s ∈ Icc (0:ℝ) R, |D s| ≤ C) (h0 : f 0 = 0) (h1 : d 0 = -2*a*κ) :
    ∀ r ∈ Icc (0:ℝ) R, |f r+2*a*κ*r| ≤ C*r^2 := by
  intro r hr
  have h := horizon_generator_tube_radial_Taylor_uniform f d D R C hR hC hf hd hD hfd hdd hBound r hr
  rw [h0,sub_zero,h1] at h
  convert h using 2; ring

end
end EMClassification
#print axioms EMClassification.horizon_original_tube_gss_uniform_from_exact_radial_jet