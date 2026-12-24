import TOD6_HORIZON_ACTUAL_NORMALIZED_ARC_AFFINE_REPARAM_JET_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_AFFINE_CLOCK_LOCAL_PULLBACK
import TOD6_HORIZON_GENERATOR_AFFINE_CLOCK_INVERSE_RANGE

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

/-- A local auxiliary-normalized null arc is an increasing
reparametrization of the actual affine equation, with its given
base and its original unit null velocity at the central event. -/
theorem horizon_actual_normalized_arc_local_affine
    (G : Cov2) (A : SpaceTimeModel → ChartBilinear) (x v : ℝ → SpaceTimeModel)
    (ε : ℝ) (hε : 0 < ε)
    (hκ : ContinuousOn (fun s => horizonNullAuxiliarySpeedCorrection G A (x s) (v s)) (Icc (-ε) ε))
    (hx : ∀ s ∈ Ioo (-ε) ε, HasDerivAt x (v s) s)
    (hv : ∀ s ∈ Ioo (-ε) ε, HasDerivAt v
      (horizonNullAuxiliarySpeedCorrection G A (x s) (v s) • v s -
        chartGamma G (x s) (v s) (v s)) s) :
    ∃ l r : ℝ, l < 0 ∧ 0 < r ∧
      ∃ ψ : ℝ → ℝ, ψ 0 = 0 ∧
      ∃ U : ℝ → SpaceTimeModel, U 0 = v 0 ∧
        ∀ t ∈ Ioo l r, ψ t ∈ Ioo (-ε) ε ∧
          HasDerivAt (x ∘ ψ) (U t) t ∧
          HasDerivAt U (-chartGamma G (x (ψ t)) (U t) (U t)) t := by
  let κ := fun s => horizonNullAuxiliarySpeedCorrection G A (x s) (v s)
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
  obtain ⟨ψ,_hψ,hClosed,hD⟩ := horizon_actual_affine_clock_has_local_original_inverse κ' hC
    (show -ε < ε by linarith)
  have hψ0 : ψ 0 = 0 := hMono.injective (((hClosed 0 ⟨hl.le,hr.le⟩).2).trans hZ.symm)
  let U := fun s => (a (ψ s))⁻¹ • v (ψ s)
  refine ⟨l,r,hl,hr,ψ,hψ0,U,by simp [U,hψ0,a,horizonGeneratorAffineFactor],?_⟩
  intro t ht
  obtain ⟨hIn,hψ'⟩ := hD t ht
  have ha := horizon_generator_affine_factor_positive κ' (ψ t)
  have hA : HasDerivAt a (κ (ψ t)*a (ψ t)) (ψ t) := by
    simpa only [κ',Function.comp_apply,hEq _ (Ioo_subset_Icc_self hIn)] using
      horizon_generator_affine_factor_derivative κ' hC (ψ t)
  exact ⟨hIn,horizon_actual_normalized_arc_affine_reparametrization_jet G A x v a ψ t
    ha hψ' hA (hx _ hIn) (hv _ hIn)⟩

end
end EMClassification
#print axioms EMClassification.horizon_actual_normalized_arc_local_affine
