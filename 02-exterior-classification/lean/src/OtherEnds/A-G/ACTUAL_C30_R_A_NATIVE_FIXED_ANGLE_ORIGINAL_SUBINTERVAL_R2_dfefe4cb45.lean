import TOD6_HORIZON_ACTUAL_NORMALIZED_ARC_LOCAL_AFFINE
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
theorem the_two_true_native_jets_of_a_horizon_line_with_its_own_scalar_nonaffinity_cancel_exactly_after_the_real_affine_clock_change
    (G : Cov2) (κ : ℝ → ℝ) (x v : ℝ → SpaceTimeModel)
    (a ψ : ℝ → ℝ) (t : ℝ)
    (ha : 0 < a (ψ t))
    (hψ : HasDerivAt ψ (a (ψ t))⁻¹ t)
    (hA : HasDerivAt a
      (κ (ψ t)*a (ψ t)) (ψ t))
    (hx : HasDerivAt x (v (ψ t)) (ψ t))
    (hv : HasDerivAt v (κ (ψ t) • v (ψ t) -
      chartGamma G (x (ψ t)) (v (ψ t)) (v (ψ t))) (ψ t)) :
    let X := x ∘ ψ
    let U := fun s => (a (ψ s))⁻¹ • v (ψ s)
    HasDerivAt X (U t) t ∧ HasDerivAt U (-chartGamma G (X t) (U t) (U t)) t := by
  dsimp only
  let e := κ (ψ t)
  let c := a (ψ t)
  let w := v (ψ t)
  let Γ := chartGamma G (x (ψ t))
  have hc : c ≠ 0 := ha.ne'
  refine ⟨hx.scomp t hψ,?_⟩
  have hV := hv.scomp t hψ
  have hC := hA.scomp t hψ
  have hI := hC.inv hc
  have hU := hI.smul hV
  convert hU using 1 <;> try rfl
  change -Γ (c⁻¹ • w) (c⁻¹ • w) =
    c⁻¹ • (c⁻¹ • (e • w - Γ w w)) + (-((c⁻¹) * (e*c)) / c^2) • w
  simp only [map_smul,smul_apply,smul_sub,smul_smul]
  have he : c⁻¹*(c⁻¹*e) + -((c⁻¹) * (e*c)) / c^2 = 0 := by field_simp; ring
  rw [sub_add_eq_add_sub,← add_smul,he,zero_smul,zero_sub]


theorem a_true_fixed_angle_generator_with_the_real_nonaffinity_of_its_own_parametrization_has_a_centered_exact_affine_parameter_and_a_physical_two_sided_inverse_throughout_the_original_local_interval
    (G : Cov2) (κ : ℝ → ℝ) (x v : ℝ → SpaceTimeModel)
    (ε : ℝ) (hε : 0 < ε)
    (hκ : ContinuousOn κ (Icc (-ε) ε))
    (hx : ∀ s ∈ Ioo (-ε) ε, HasDerivAt x (v s) s)
    (hv : ∀ s ∈ Ioo (-ε) ε, HasDerivAt v
      (κ s • v s -
        chartGamma G (x s) (v s) (v s)) s) :
    ∃ (Φ : ℝ → ℝ) (l r : ℝ), Φ 0 = 0 ∧ StrictMono Φ ∧ l=Φ (-ε) ∧ r=Φ ε ∧ l < 0 ∧ 0 < r ∧
      ∃ ψ : ℝ → ℝ, ψ 0 = 0 ∧ Continuous ψ ∧ (∀u∈Icc (-ε) ε, ψ (Φ u)=u) ∧
      ∃ U : ℝ → SpaceTimeModel, U 0 = v 0 ∧ (∀u∈Icc (-ε) ε,∃c:ℝ,0<c ∧ U (Φ u)=c • v u) ∧
        ∀ t ∈ Ioo l r, ψ t ∈ Ioo (-ε) ε ∧
          HasDerivAt (x ∘ ψ) (U t) t ∧
          HasDerivAt U (-chartGamma G (x (ψ t)) (U t) (U t)) t := by
  let f := fun s : ℝ => max (-ε) (min ε s)
  have hF : Continuous f := continuous_const.max (continuous_const.min continuous_id)
  have hFit (s : ℝ) : f s ∈ Icc (-ε) ε := ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  have hEq (s : ℝ) (hs : s ∈ Icc (-ε) ε) : f s = s := by
    simp only [f,min_eq_right hs.2,max_eq_right hs.1]
  let κ' := κ ∘ f
  have hC : Continuous κ' := continuousOn_univ.mp (hκ.comp hF.continuousOn (fun s _ => hFit s))
  let Φ := horizonGeneratorAffineClock κ'
  let a := horizonGeneratorAffineFactor κ'
  have hZ : Φ 0 = 0 := by simp [Φ,horizonGeneratorAffineClock]
  have hMono : StrictMono Φ := horizon_generator_affine_clock_strict_mono κ' hC
  let l := Φ (-ε)
  let r := Φ ε
  have hl : l < 0 := hZ ▸ hMono (neg_lt_zero.mpr hε)
  have hr : 0 < r := hZ ▸ hMono hε
  obtain ⟨ψ,hψ,hClosed,hD⟩ := horizon_actual_affine_clock_has_local_original_inverse κ' hC
    (show -ε < ε by linarith)
  have hψ0 : ψ 0 = 0 := hMono.injective (((hClosed 0 ⟨hl.le,hr.le⟩).2).trans hZ.symm)
  let U := fun s => (a (ψ s))⁻¹ • v (ψ s)
  have right (u : ℝ) (hu : u ∈ Icc (-ε) ε) : ψ (Φ u) = u := by
    apply hMono.injective
    exact (hClosed (Φ u) ⟨hMono.monotone hu.1,hMono.monotone hu.2⟩).2
  refine ⟨Φ,l,r,hZ,hMono,rfl,rfl,hl,hr,ψ,hψ0,hψ,right,U,by simp [U,hψ0,a,horizonGeneratorAffineFactor],?_,?_⟩
  · intro u hu
    refine ⟨(a u)⁻¹,inv_pos.mpr (horizon_generator_affine_factor_positive κ' u),?_⟩
    change (a (ψ (Φ u)))⁻¹ • v (ψ (Φ u))=(a u)⁻¹ • v u
    rw [right u hu]
  intro t ht
  obtain ⟨hIn,hψ'⟩ := hD t ht
  have ha := horizon_generator_affine_factor_positive κ' (ψ t)
  have hA : HasDerivAt a (κ (ψ t)*a (ψ t)) (ψ t) := by
    simpa only [κ',Function.comp_apply,hEq _ (Ioo_subset_Icc_self hIn)] using
      horizon_generator_affine_factor_derivative κ' hC (ψ t)
  exact ⟨hIn,the_two_true_native_jets_of_a_horizon_line_with_its_own_scalar_nonaffinity_cancel_exactly_after_the_real_affine_clock_change G κ x v a ψ t
    ha hψ' hA (hx _ hIn) (hv _ hIn)⟩

end
end EMClassification
#print axioms EMClassification.a_true_fixed_angle_generator_with_the_real_nonaffinity_of_its_own_parametrization_has_a_centered_exact_affine_parameter_and_a_physical_two_sided_inverse_throughout_the_original_local_interval
