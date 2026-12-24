import TOD6_OTHER_END_ACTUAL_NULL_CONSTRAINT_READS_CUT_UNIT_CONORMAL_R2
open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Even with either sign of the actual cooriented null covector, its
pairing with the future unit cut normal is nonzero. The native defining
function is unchanged. In particular the sign of its inward
coefficient is never lost by normalization. -/
theorem other_end_actual_normalizes_same_nonzero_null_covector_either_sign
    (i : X → V) (x : X) (h : V → ℝ)
    (B : V →L[ℝ] V →L[ℝ] ℝ) (G : X →ₗ[ℝ] X →ₗ[ℝ] ℝ)
    (hB : ∀ u v, B u v = B v u)
    (n k : V) (κ : ℝ)
    (hi : DifferentiableAt ℝ i x) (hh : DifferentiableAt ℝ h (i x))
    (hn : B n n = -1) (hnJ : ∀ w, B n (fderiv ℝ i x w) = 0)
    (hG : ∀ v w, B (fderiv ℝ i x v) (fderiv ℝ i x w) = G v w)
    (hSplit : ∀ K, ∃ v, K = (-B n K) • n + fderiv ℝ i x v)
    (hPos : ∀ x ≠ 0, 0 < G x x) (hk0 : k ≠ 0) (hk : B k k = 0)
    (hd : ∀ w, fderiv ℝ h (i x) w = κ * B k w) :
    ∃ v : X, G v v = 1 ∧ k = (-B n k) • (n + fderiv ℝ i x v) ∧
      ∀ w : X, fderiv ℝ (h ∘ i) x w = (κ*(-B n k)) * G v w := by
  let s := -B n k
  have hs : s ≠ 0 := by
    intro hs0
    obtain ⟨v,hv⟩ := hSplit k
    have hv' : k = fderiv ℝ i x v := by
      change k = s • n+fderiv ℝ i x v at hv
      simpa only [hs0,zero_smul,zero_add] using hv
    have hNe : v ≠ 0 := by
      intro h
      apply hk0
      rw [hv',h,map_zero]
    have hP := hPos v hNe
    rw [hv',hG] at hk
    exact hP.ne' hk
  let K := s⁻¹ • k
  have hK : B n K = -1 := by
    change B n (s⁻¹ • k) = -1
    rw [map_smul,smul_eq_mul]
    have hs' : B n k = -s := by simp [s]
    rw [hs',mul_neg,inv_mul_cancel₀ hs]
  have hK₀ : B K K = 0 := by
    simp [K,map_smul,hk]
  have hR : k = s • K := by
    change k = s • (s⁻¹ • k)
    rw [smul_smul,mul_inv_cancel₀ hs,one_smul]
  have hD (w : V) : fderiv ℝ h (i x) w = (κ*s)* B K w := by
    rw [hd w,hR,map_smul,smul_apply,smul_eq_mul,mul_assoc]
  obtain ⟨v,hv,hvv,hread⟩ :=
    other_end_actual_null_constraint_reads_cut_unit_conormal i x h B G hB n K (κ*s)
      hi hh hn hnJ hG (hSplit K) hK hK₀ hD
  exact ⟨v,hv,hR.trans (congrArg (fun u : V => s • u) hvv),hread⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_normalizes_same_nonzero_null_covector_either_sign


