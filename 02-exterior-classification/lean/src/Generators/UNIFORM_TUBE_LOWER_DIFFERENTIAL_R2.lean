import TOD6_HORIZON_GENERATOR_UNIFORM_ANNULUS_EXCLUSION
import TOD6_HORIZON_UNIFORM_ELLIPTIC

open Set Filter Metric Function
namespace EMClassification
noncomputable section

/-- Uniform lower singular-value bound for the differential of the true
tube. The parameter B is a compact family of normalized real frames;
injectivity only has to be checked at zero screen/radial offset. -/
theorem horizon_generator_uniform_tube_lower_differential
    {B E F : Type*} [TopologicalSpace B] [CompactSpace B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (J : E × B → E →L[ℝ] F) (hJ : Continuous J)
    (hInjective : ∀ b : B, Injective (J (0,b))) :
    ∃ ε > 0, ∃ c > 0, ∀ x : E, ‖x‖ < ε → ∀ b : B, ∀ v : E,
      c*‖v‖ ≤ ‖J (x,b) v‖ := by
  let S := sphere (0:E) 1
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere (0:E) 1)
  let g := fun q : E × (B × S) => ‖J (q.1,q.2.1) q.2.2.val‖
  have hg : Continuous g :=
    ((hJ.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).clm_apply
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).norm
  have hp (q : B × S) : 0 < g (0,q) := by
    have hn : q.2.val ≠ 0 := by
      have h1 : ‖q.2.val‖ = 1 := by simpa only [S,mem_sphere,dist_zero_right] using q.2.property
      intro hz
      simp [hz] at h1
    change 0 < ‖J ((0:E),q.1) q.2.val‖
    apply norm_pos_iff.mpr
    intro hz
    exact hn (hInjective q.1 (hz.trans (map_zero (J ((0:E),q.1))).symm))
  by_cases hne : (Set.univ : Set (B × S)).Nonempty
  · have hC : Continuous (fun q : B × S => g (0,q)) := hg.comp (continuous_const.prodMk continuous_id)
    obtain ⟨q,_,hmin⟩ := isCompact_univ.exists_isMinOn hne hC.continuousOn
    let c := g (0,q)/2
    have hc : 0 < c := half_pos (hp q)
    let Z := {w : E × (B × S) | g w ≤ c}
    have hZ : IsClosed Z := isClosed_le hg continuous_const
    have h0 (w : B × S) : ((0:E),w) ∉ Z := by
      have hh : g (0,q) ≤ g (0,w) := hmin (mem_univ w)
      change ¬ g (0,w) ≤ c
      dsimp [c]
      linarith only [hh,hp q]
    obtain ⟨ε,hε,hGood⟩ := horizonGenerator_uniform_annulus_exclusion Z hZ h0
    refine ⟨ε,hε,c,hc,?_⟩
    intro x hx b v
    by_cases hv : v = 0
    · simp [hv]
    have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have hov : ‖v‖⁻¹ • v ∈ S := by
      simp only [S,mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),inv_mul_cancel₀ hn]
    let w : S := ⟨‖v‖⁻¹ • v,hov⟩
    have hG : c < ‖J (x,b) (‖v‖⁻¹ • v)‖ := lt_of_not_ge (hGood x hx (b,w))
    have hP := mul_le_mul_of_nonneg_left hG.le (norm_nonneg v)
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      ← mul_assoc,mul_inv_cancel₀ hn,one_mul] at hP
    nlinarith only [hP]
  · refine ⟨1,by norm_num,1,by norm_num,?_⟩
    intro x hx b v
    have hv : v = 0 := by
      by_contra h
      have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr h
      have hw : ‖v‖⁻¹ • v ∈ S := by
        simp only [S,mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),inv_mul_cancel₀ hn]
      exact hne ⟨(b,⟨_,hw⟩),mem_univ _⟩
    simp [hv]

end
end EMClassification
#print axioms EMClassification.horizon_generator_uniform_tube_lower_differential