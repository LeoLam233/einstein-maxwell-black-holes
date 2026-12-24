import TOD6_HORIZON_UNIFORM_ELLIPTIC

open Set Metric
namespace EMClassification
noncomputable section

/-- A positive screen on a compact base has a uniform lower norm bound
on its actual moving annihilator. Applied to λ and the null conormal,
this justifies compactness of the normalized evolving frame. -/
theorem horizon_generator_uniform_screen_lower
    {X E : Type*} [TopologicalSpace X] [T2Space X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Set X) (hK : IsCompact K)
    (B : X → E →L[ℝ] E →L[ℝ] ℝ)
    (lam tang : X × E → ℝ) (hLam : Continuous lam) (hTang : Continuous tang)
    (hB : Continuous (fun p : X × E => B p.1 p.2 p.2))
    (hLin : ∀ x a (v : E), lam (x,a • v) = a * lam (x,v) ∧
      tang (x,a • v) = a * tang (x,v))
    (hPos : ∀ x ∈ K, ∀ v : E, lam (x,v) = 0 → tang (x,v) = 0 → v ≠ 0 → 0 < B x v v) :
    ∃ c > 0, ∀ x ∈ K, ∀ v : E, lam (x,v) = 0 → tang (x,v) = 0 →
      c * ‖v‖^2 ≤ B x v v := by
  let U : Set (X × E) := (K ×ˢ sphere (0:E) 1) ∩
    ({p | lam p = 0} ∩ {p | tang p = 0})
  have hU : IsCompact U :=
    (hK.prod (isCompact_sphere (0:E) 1)).inter_right
      ((isClosed_eq hLam continuous_const).inter (isClosed_eq hTang continuous_const))
  have unit (x : X) (hx : x ∈ K) (v : E) (hl : lam (x,v) = 0)
      (ht : tang (x,v) = 0) (hv : v ≠ 0) : (x,‖v‖⁻¹ • v) ∈ U := by
    have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have hnn : 0 ≤ ‖v‖⁻¹ := inv_nonneg.mpr (norm_nonneg v)
    obtain ⟨hl',ht'⟩ := hLin x ‖v‖⁻¹ v
    exact ⟨⟨hx,by simp only [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg hnn,inv_mul_cancel₀ hn]⟩,
      ⟨hl'.trans (by rw [hl,mul_zero]),ht'.trans (by rw [ht,mul_zero])⟩⟩
  by_cases hne : U.Nonempty
  · obtain ⟨p,hp,hm⟩ := hU.exists_isMinOn hne hB.continuousOn
    have hp' : p.2 ≠ 0 := by
      have hh : ‖p.2‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using hp.1.2
      intro hz
      simp [hz] at hh
    refine ⟨B p.1 p.2 p.2,hPos p.1 hp.1.1 p.2 hp.2.1 hp.2.2 hp',?_⟩
    intro x hx v hl ht
    by_cases hv : v = 0
    · simp [hv]
    have hy : B p.1 p.2 p.2 ≤ B x (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) :=
      hm (unit x hx v hl ht hv)
    have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have hv' : ‖v‖ • (‖v‖⁻¹ • v) = v := by rw [smul_smul,mul_inv_cancel₀ hn,one_smul]
    have he : ‖v‖^2 * B x (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) = B x v v := by
      conv_rhs => rw [← hv']
      simp only [map_smul,smul_apply,smul_eq_mul]
      ring
    calc
      B p.1 p.2 p.2 * ‖v‖^2 = ‖v‖^2 * B p.1 p.2 p.2 := mul_comm _ _
      _ ≤ ‖v‖^2 * B x (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) :=
        mul_le_mul_of_nonneg_left hy (sq_nonneg _)
      _ = B x v v := he
  · refine ⟨1,by norm_num,?_⟩
    intro x hx v hl ht
    have hv : v = 0 := by
      by_contra hn
      exact hne ⟨_,unit x hx v hl ht hn⟩
    simp [hv]

end
end EMClassification
#print axioms EMClassification.horizon_generator_uniform_screen_lower