import integration_tod3.RestActualProperEndNoEscape

/-! The no-inner-end finite-time bound only needs the radial
derivative in the true exterior tail. There is no need to continue
an asymptotic radius as a differentiable function through the core.
Take the last crossing of a fixed physical radial level and apply
the ordinary mean value theorem on the final tail component. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem rest_mass_actual_lipschitz_scalar_inside_interval
    (f : ℝ→ℝ) (a b c : ℝ) (ab : a<b)
    (C : ContinuousOn f (Icc a b))
    (D : ∀ s∈Ioo a b,∃ d : ℝ,HasDerivAt f d s ∧ |d|≤c) :
    |f b-f a|≤c*(b-a) := by
  have G : DifferentiableOn ℝ f (Ioo a b) :=
    fun s hs=>((D s hs).choose_spec.1).differentiableAt.differentiableWithinAt
  obtain ⟨s,hs,E⟩ := exists_deriv_eq_slope f ab C G
  obtain ⟨d,dF,dC⟩ := D s hs
  have H := mul_le_mul_of_nonneg_right dC (sub_nonneg.mpr ab.le)
  have R := (eq_div_iff (sub_ne_zero.mpr ab.ne')).mp (dF.deriv.symm.trans E)
  rw [←R,abs_mul,abs_of_pos (sub_pos.mpr ab)]
  exact H

theorem rest_mass_actual_outer_tail_derivative_bounds_whole_prefix_radius
    (f : ℝ→ℝ) (T R C : ℝ) (T0 : 0≤T) (C0 : 0≤C)
    (fc : ContinuousOn f (Icc 0 T))
    (D : ∀ t∈Ioo (0:ℝ) T,R<f t→∃ d : ℝ,HasDerivAt f d t ∧ |d|≤C) :
    f T≤max (f 0) R+C*T := by
  have CT : 0≤C*T := mul_nonneg C0 T0
  by_cases ft : f T≤R
  · exact ft.trans ((le_max_right _ _).trans (le_add_of_nonneg_right CT))
  rcases T0.eq_or_lt with z|Tpos
  · rw [←z,mul_zero,add_zero]
    exact le_max_left _ _
  let K : Set ℝ := {s | s∈Icc 0 T ∧ f s≤R}
  have Kc : IsClosed K := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro s hs
    by_cases S : s∈Icc (0:ℝ) T
    · have r : R<f s := lt_of_not_ge (fun H=>hs ⟨S,H⟩)
      have J : ∀ᶠ t in 𝓝[Icc (0:ℝ) T] s,R<f t := (fc s S).eventually (Ioi_mem_nhds r)
      rw [eventually_nhdsWithin_iff] at J
      have E : ∀ᶠ t in 𝓝 s,t∉K := J.mono (fun t ht hK=>not_le_of_gt (ht hK.1) hK.2)
      exact E
    · have J : ∀ᶠ t in 𝓝 s,t∉Icc (0:ℝ) T := isClosed_Icc.isOpen_compl.mem_nhds S
      have E : ∀ᶠ t in 𝓝 s,t∉K := J.mono (fun t ht hK=>ht hK.1)
      exact E
  by_cases Kn : K.Nonempty
  · have Kk := (isCompact_Icc : IsCompact (Icc (0:ℝ) T)).of_isClosed_subset Kc (fun _ h=>h.1)
    obtain ⟨s,hs,hsmax⟩ := Kk.exists_isMaxOn (f:=id) Kn continuous_id.continuousOn
    have sT : s<T := lt_of_le_of_ne hs.1.2 (fun H=>ft (H ▸ hs.2))
    have Ds (t : ℝ) (ht : t∈Ioo s T) : ∃ d : ℝ,HasDerivAt f d t ∧ |d|≤C := by
      have tc : t∈Ioo (0:ℝ) T := ⟨hs.1.1.trans_lt ht.1,ht.2⟩
      apply D t tc
      by_contra! q
      have tk : t∈K := ⟨⟨tc.1.le,tc.2.le⟩,q⟩
      exact not_le_of_gt ht.1 (hsmax tk)
    have P := rest_mass_actual_lipschitz_scalar_inside_interval f s T C sT
      (fc.mono (Icc_subset_Icc hs.1.1 le_rfl)) Ds
    have H := (le_abs_self _).trans P
    have J := mul_le_mul_of_nonneg_left (sub_le_self T hs.1.1) C0
    have B := le_max_right (f 0) R
    linarith only [H,J,B,hs.2]
  · have P := rest_mass_actual_lipschitz_scalar_inside_interval f 0 T C Tpos fc
      (fun t ht=>D t ht (lt_of_not_ge (fun h=>Kn ⟨t,⟨⟨ht.1.le,ht.2.le⟩,h⟩⟩)))
    rw [sub_zero] at P
    have J := (le_abs_self _).trans P
    have H := le_max_left (f 0) R
    linarith only [J,H]

#print axioms rest_mass_actual_lipschitz_scalar_inside_interval
#print axioms rest_mass_actual_outer_tail_derivative_bounds_whole_prefix_radius
end
end EMClassification.Tod3.RestHarmonic
