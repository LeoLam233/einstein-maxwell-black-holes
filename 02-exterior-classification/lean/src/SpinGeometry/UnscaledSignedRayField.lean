import C30RSeatSpin.TrueNormalizedSignedRays
import C30RSeatSpin.SignedRayMassDilation

/-! Return the genuine signed ray transport to the actual original mass
and the unscaled harmonic chart: local vector and radial coframe scale
in opposite directions. Only the positive measured mass remains in the
constant of the unscaled error. -/
namespace EMClassification.Tod3.SpinEnd.C30RSeatSpin
open Set Filter Function MeasureTheory Tod4 SpinClifford RestHarmonic PairedGeometry SwitchedFlux C30RSeatFlux EMClassification.PairedFlux
open scoped Topology ContDiff Matrix Manifold BigOperators
noncomputable section

theorem actual_unscaled_physical_field_rows_pay_both_signed_radial_errors_on_their_own_original_ray
    {V:Type*}{f:Filter V} (gC:SpatialCov2) (TV ZV:V→SpaceModel→Tangent) (Er Φ:SpaceModel→ℂ) (β:ℂ)
    (Λ:SpaceModel→ℝ) (S:V→ActualPairSlot) (ef X:V→V3) (y:V→SpaceModel) (L μ:ℝ) (Lp:1≤L) (μp:0<μ)
    (far:Tendsto (fun j=>‖y j‖) f atTop)
    (old:∀ᶠj in f,PhysicalPotGradOriginalRows gC (TV j) (ZV j) Er Φ β Λ (S j) (ef j) (X j) (y j) L μ):
    ∃C≥0,∀ᶠj in f,∀σ:ℝ,|σ|≤1→
      |dot3 (EStar (S j) (ef j) (-(actualWeakErnstP Er (y j)).im)-(σ/2) • cross3 (X j) (S j).c)
          ((actualSpinCoframe (gC (y j))).mulVec (y j).ofLp) -
          fderiv ℝ (Real.log ∘ Λ) (y j) (y j)| ≤ C/‖y j‖:=by
  let x:=fun j=>μ⁻¹ • y j
  have xy (j:V):μ • x j=y j:=by simp only [x,smul_smul,mul_inv_cancel₀ μp.ne',one_smul]
  have scale:Tendsto (fun j=>‖x j‖) f atTop:=by
    refine tendsto_atTop.mpr (fun a=>?_ )
    filter_upwards [far.eventually_ge_atTop (a*μ)] with j hj
    simpa only [x,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr μp),inv_mul_eq_div,le_div_iff₀ μp] using hj
  let S':=fun j=>actualSpinTheOldPairInOriginalMassUnits μ (S j)
  let g:=fun z=>gC (μ • z)
  let ht:=fun z=>Λ (μ • z)
  let Er':=fun z=>Er (μ • z)
  let Φ':=fun z=>Φ (μ • z)
  have raw:∀ᶠj in f,PhysicalPotGradLocalRows g (fun z=>μ • TV j (μ • z)) (fun z=>μ • ZV j (μ • z))
      Er' Φ' β ht (S' j) (μ • ef j) (X j) (x j) L:=by
    filter_upwards [old] with j hj
    exact physical_potgrad_commutes_with_local_mass_units gC (TV j) (ZV j) Er Φ β Λ (S j) (ef j) (X j) (x j) L μ μp (by rw [xy];exact hj)
  obtain ⟨C,cp,ray⟩:=the_actual_normalized_field_rows_pay_both_signed_radial_errors_with_one_integrable_price g
    (fun j z=>μ • TV j (μ • z)) (fun j z=>μ • ZV j (μ • z)) Er' Φ' β ht S'
    (fun j=>μ • ef j) X x L Lp scale raw
  refine ⟨C*μ,mul_nonneg cp μp.le,?_⟩
  filter_upwards [old,ray,scale.eventually_gt_atTop 0] with j hj estimate xp
  intro σ hp
  have pr:0<Λ (y j):=(half_pos xp).trans_le hj.lower
  have pos:0<Λ (μ • x j):=by rw [xy];exact pr
  have dif:DifferentiableAt ℝ Λ (μ • x j):=by rw [xy];exact hj.ljet
  have bv:actualWeakErnstP Er' (x j)=actualWeakErnstP Er (y j):=by simp only [actualWeakErnstP,actualWeakErnstU,Er',xy]
  have one:=estimate σ hp
  rw [bv] at one
  change |dot3 (EStar (actualSpinTheOldPairInOriginalMassUnits μ (S j)) (μ • ef j) (-(actualWeakErnstP Er (y j)).im)
    -(σ/2) • cross3 (X j) (actualSpinTheOldPairInOriginalMassUnits μ (S j)).c)
      ((actualSpinCoframe (gC (μ • x j))).mulVec (x j).ofLp)-fderiv ℝ (Real.log ∘ (fun z=>Λ (μ • z))) (x j) (x j)|≤_ at one
  rw [the_two_signed_contractions_read_the_same_raw_physical_ray_in_either_mass_chart,
      the_true_log_lapse_radial_derivative_is_unchanged_after_mass_dilation Λ μ (x j) pos dif,xy] at one
  refine one.trans_eq ?_
  change C/‖μ⁻¹ • y j‖=(C*μ)/‖y j‖
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr μp)]
  simp only [div_eq_mul_inv,_root_.mul_inv_rev,inv_inv]
  ring

#print axioms actual_unscaled_physical_field_rows_pay_both_signed_radial_errors_on_their_own_original_ray
end
end EMClassification.Tod3.SpinEnd.C30RSeatSpin