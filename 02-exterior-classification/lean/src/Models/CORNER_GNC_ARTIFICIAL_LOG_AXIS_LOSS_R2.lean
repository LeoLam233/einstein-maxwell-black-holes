import Mathlib.Tactic

/-! C30R L2149–2167. The same log-conversion loss can be paid
at each axis separately, not just at the codimension-two origin.
This is the estimate consumed by actual zero extension. -/
namespace EMClassification.WedgeEdge
noncomputable section
set_option autoImplicit false

theorem gnc_artificial_corner_absorbs_both_axis_losses
    (A B κ C w:ℝ) (a:0<A) (b:0<B) (A₁:A≤1) (B₁:B≤1)
    (k:0<κ) (C₀:0≤C) (p q N:ℕ)
    (flat:|w|≤C*(κ*A*B/2)^(N+p+q)) :
    |w/(A^p*B^q)|≤C*(κ/2)^(N+p+q)*A^N ∧
      |w/(A^p*B^q)|≤C*(κ/2)^(N+p+q)*B^N := by
  let m := N+p+q
  have den : 0<A^p*B^q := mul_pos (pow_pos a _) (pow_pos b _)
  have F : |w/(A^p*B^q)|≤C*(κ*A*B/2)^m/(A^p*B^q) := by
    rw [abs_div,abs_of_pos den]
    exact div_le_div_of_nonneg_right flat den.le
  have K : (κ*A*B/2)^m=(κ/2)^m*(A^m*B^m) := by
    rw [show κ*A*B/2=(κ/2)*(A*B) by ring,mul_pow,mul_pow]
  have H : C*(κ*A*B/2)^m/(A^p*B^q)=C*(κ/2)^m*(A^(N+q)*B^(N+p)) := by
    rw [K]
    have HA : A^m=A^(N+q)*A^p := by rw [←pow_add];congr 1;omega
    have HB : B^m=B^(N+p)*B^q := by rw [←pow_add]
    rw [HA,HB]
    field_simp [a.ne',b.ne']
  rw [H] at F
  have pos : 0≤C*(κ/2)^m := mul_nonneg C₀ (pow_nonneg (by positivity) _)
  have L : A^(N+q)*B^(N+p)≤A^N := by
    rw [pow_add A]
    calc
      _≤(A^N*A^q)*1 := 
        mul_le_mul_of_nonneg_left (pow_le_one₀ b.le B₁) (mul_nonneg (pow_nonneg a.le _) (pow_nonneg a.le _))
      _≤A^N := by simpa only [mul_one] using
        (mul_le_mul_of_nonneg_left (pow_le_one₀ a.le A₁) (pow_nonneg a.le N))
  have R : A^(N+q)*B^(N+p)≤B^N := by
    rw [pow_add B]
    calc
      _≤1*(B^N*B^p) :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ a.le A₁) (mul_nonneg (pow_nonneg b.le _) (pow_nonneg b.le _))
      _≤B^N := by simpa only [one_mul,mul_one] using
        (mul_le_mul_of_nonneg_left (pow_le_one₀ b.le B₁) (pow_nonneg b.le N))
  exact ⟨F.trans (mul_le_mul_of_nonneg_left L pos),F.trans (mul_le_mul_of_nonneg_left R pos)⟩

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_artificial_corner_absorbs_both_axis_losses
