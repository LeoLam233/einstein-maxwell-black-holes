import integration_tod3.RestActualCompleteRegionNoBoundary

/-! A true affine geodesic cannot reach a first boundary point if
its original stationary time and a proper spatial exhaustion have
uniform bounded speeds on every prefix in the exterior. This is
an alternative to first constructing a global Euclidean isometry;
it does not presume affine completeness of the region to be proved. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem rest_mass_actual_lipschitz_scalar_on_closed_prefix
    (f : ℝ→ℝ) (c t : ℝ) (t0 : 0≤t) (D : ∀ s∈Icc 0 t,
      ∃ d : ℝ,HasDerivAt f d s ∧ |d|≤c) :
    |f t-f 0|≤c*t := by
  rcases t0.eq_or_lt with h|h
  · rw [←h,sub_self,abs_zero,mul_zero]
  have F : ContinuousOn f (Icc 0 t) :=
    fun s hs=>((D s hs).choose_spec.1).continuousAt.continuousWithinAt
  have G : DifferentiableOn ℝ f (Ioo 0 t) :=
    fun s hs=>((D s (Ioo_subset_Icc_self hs)).choose_spec.1).differentiableAt.differentiableWithinAt
  obtain ⟨s,hs,E⟩ := exists_deriv_eq_slope f h F G
  rw [sub_zero] at E
  obtain ⟨d,dF,dC⟩ := D s (Ioo_subset_Icc_self hs)
  have H := mul_le_mul_of_nonneg_right dC h.le
  have R := (eq_div_iff h.ne').mp (dF.deriv.symm.trans E)
  rw [←R,abs_mul,abs_of_pos h]
  exact H

theorem rest_mass_actual_proper_control_first_escape_impossible
    {X : Type*} [TopologicalSpace X] [T2Space X]
    (E : Set X) (Eo : IsOpen E) (b : ℝ→X) (bc : Continuous b)
    (b0 : b 0∈E) (clock radial : X→ℝ)
    (proper : ∀ c d : ℝ,IsCompact
      (E ∩ {x | |clock x-clock (b 0)|≤c ∧ |radial x-radial (b 0)|≤d}))
    (c d : ℝ) (c0 : 0≤c) (d0 : 0≤d)
    (preBound : ∀ t∈Icc (0:ℝ) 1,MapsTo b (Icc 0 t) E→
      (∀ s∈Icc 0 t,∃ ξ,HasDerivAt (clock ∘ b) ξ s ∧ |ξ|≤c) ∧
      (∀ s∈Icc 0 t,∃ ξ,HasDerivAt (radial ∘ b) ξ s ∧ |ξ|≤d)) :
    MapsTo b (Icc (0:ℝ) 1) E := by
  by_contra no
  let T := Icc (0:ℝ) 1 ∩ b ⁻¹' Eᶜ
  have TC : IsCompact T := isCompact_Icc.inter_right (Eo.isClosed_compl.preimage bc)
  have TN : T.Nonempty := by
    by_contra h
    apply no
    intro t ht
    by_contra q
    exact h ⟨t,ht,q⟩
  obtain ⟨s,hs,S⟩ := TC.exists_isMinOn (f:=id) TN continuous_id.continuousOn
  have hs0 : 0<s := lt_of_le_of_ne hs.1.1 (fun H=>hs.2 (H ▸ b0))
  let K := E ∩ {x | |clock x-clock (b 0)|≤c ∧ |radial x-radial (b 0)|≤d}
  have KC : IsClosed K := (proper c d).isClosed
  have inside (t : ℝ) (ht : t∈Ico (0:ℝ) s) : b t∈K := by
    have J (r : ℝ) (hr : r∈Icc (0:ℝ) t) : b r∈E := by
      by_contra nh
      have tk : r∈T := ⟨⟨hr.1,hr.2.trans (ht.2.le.trans hs.1.2)⟩,nh⟩
      exact not_le_of_gt (hr.2.trans_lt ht.2) (S tk)
    have gr : t∈Icc (0:ℝ) 1 := ⟨ht.1,ht.2.le.trans hs.1.2⟩
    have P := preBound t gr J
    have A := rest_mass_actual_lipschitz_scalar_on_closed_prefix (clock ∘ b) c t ht.1 P.1
    have B := rest_mass_actual_lipschitz_scalar_on_closed_prefix (radial ∘ b) d t ht.1 P.2
    have hÁ : c*t≤c := by
      simpa only [mul_one] using (mul_le_mul_of_nonneg_left gr.2 c0)
    have hB : d*t≤d := by
      simpa only [mul_one] using (mul_le_mul_of_nonneg_left gr.2 d0)
    exact ⟨J t ⟨ht.1,le_rfl⟩,A.trans hÁ,B.trans hB⟩
  have Scl : s∈closure (Ico (0:ℝ) s) := by
    rw [closure_Ico hs0.ne]
    exact ⟨hs0.le,le_rfl⟩
  have H : b s∈K := (closure_minimal inside (KC.preimage bc)) Scl
  exact hs.2 H.1

#print axioms rest_mass_actual_lipschitz_scalar_on_closed_prefix
#print axioms rest_mass_actual_proper_control_first_escape_impossible
end
end EMClassification.Tod3.RestHarmonic
