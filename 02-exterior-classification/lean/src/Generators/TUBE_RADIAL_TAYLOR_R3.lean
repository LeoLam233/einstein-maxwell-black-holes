import TOD2_WEDGE_TAYLOR_R3

open Set
namespace EMClassification
noncomputable section

theorem horizon_generator_tube_radial_Taylor_uniform
    (f d D : ℝ → ℝ) (R C : ℝ) (_hR : 0 ≤ R) (hC : 0 ≤ C)
    (hf : ContinuousOn f (Icc 0 R)) (hd : ContinuousOn d (Icc 0 R))
    (hD : ContinuousOn D (Icc 0 R))
    (hfd : ∀ s ∈ Ioo (0:ℝ) R, HasDerivAt f (d s) s)
    (hdd : ∀ s ∈ Ioo (0:ℝ) R, HasDerivAt d (D s) s)
    (hBound : ∀ s ∈ Icc (0:ℝ) R, |D s| ≤ C) :
    ∀ r ∈ Icc (0:ℝ) R, |f r-f 0-r*d 0| ≤ C*r^2 := by
  intro r hr
  let g := fun s : ℝ => f s-s*d 0
  have hK : Icc (0:ℝ) r ⊆ Icc 0 R := fun _ h => ⟨h.1,h.2.trans hr.2⟩
  have hO : Ioo (0:ℝ) r ⊆ Ioo 0 R := fun _ h => ⟨h.1,h.2.trans_le hr.2⟩
  have hb (s : ℝ) (hs : s ∈ Icc (0:ℝ) r) : ‖d s-d 0‖ ≤ r*C := by
    have hsK : Icc (0:ℝ) s ⊆ Icc 0 R := fun _ h => ⟨h.1,h.2.trans (hK hs).2⟩
    have hsO : Ioo (0:ℝ) s ⊆ Ioo 0 R := fun _ h => ⟨h.1,h.2.trans_le (hK hs).2⟩
    exact (original_wedge_interval_motion d D s C hs.1 (hd.mono hsK) (hD.mono hsK)
      (fun u hu => hdd u (hsO hu)) (fun u hu => by rw [Real.norm_eq_abs]; exact hBound u (hsK hu))).trans
        (mul_le_mul_of_nonneg_right hs.2 hC)
  have hgc : ContinuousOn g (Icc 0 r) :=
    (hf.mono hK).sub (continuous_id.continuousOn.mul continuousOn_const)
  have hdc : ContinuousOn (fun s => d s-d 0) (Icc 0 r) := (hd.mono hK).sub continuousOn_const
  have hgd (s : ℝ) (hs : s ∈ Ioo (0:ℝ) r) : HasDerivAt g (d s-d 0) s := by
    change HasDerivAt (f - fun t => t*d 0) (d s-d 0) s
    simpa only [id_eq,one_mul] using (hfd s (hO hs)).sub ((hasDerivAt_id s).mul_const (d 0))
  have hn := original_wedge_interval_motion g (fun s => d s-d 0) r (r*C) hr.1 hgc hdc hgd hb
  rw [Real.norm_eq_abs] at hn
  dsimp [g] at hn
  rw [zero_mul,sub_zero] at hn
  convert hn using 1 <;> ring_nf

end
end EMClassification
#print axioms EMClassification.horizon_generator_tube_radial_Taylor_uniform
