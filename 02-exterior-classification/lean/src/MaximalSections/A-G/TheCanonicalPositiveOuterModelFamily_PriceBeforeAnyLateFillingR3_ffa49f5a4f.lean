import C30RTod5TheExactCanonicalOuterFlatModelHasItsTrueDiagonalInverseAndNoShiftAtEveryPositiveParameterR2
import C30RTod5UniformTrueFlatParameterModelFloorsPayAllActualOuterWeakFluxPricesWithoutFreezingTheSharpSpatialBlockAtOne
import C30RTod5OneCompactTrueFlatModelFamilyPaysAllActualNonlinearCutoffInversePricesAndTheFasterMixedColumnOnTheWholePositiveBandR2

namespace EMClassification.Tod4
open Set Filter Function Matrix Metric
open Tod3.SpinClifford Tod3.StationaryTransform
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section

/-- The constants come from the genuine closed family of exterior
Cartesian flat models. The spatial coefficient is allowed to
change with the physical parameter. -/
theorem c30rTod5_the_positive_harmonic_outer_model_pays_one_family_wide_cutoff_reserve_and_all_unweighted_elliptic_prices
    (δ:ℝ)(dp:0<δ)(d1:δ≤1):
    ∃ε>0,∃a b m₀ Mt ma U:ℝ,0<a ∧ 0<b ∧ 0<m₀ ∧ 0≤Mt ∧ 0<ma ∧ 0≤U ∧
      ∀s∈Icc δ 1,∀(G:C30RTod5AnnulusTensor)(χ:ℝ),χ∈Icc (0:ℝ) 1→
        let M:=c30rTod5CanonicalUnitOuterCartesianModel s
        dist G M<ε→G.transpose=G→
        (∃Z:SpaceTimeModel≃L[ℝ]SpaceTimeModel,∀a b,actualFillingPair4 G a b=graphMinkowskiPair (Z a) (Z b))→
        let F:=c30rTod5GenuineNativeTemporalCutoff G M χ
        G.det<0 ∧ (G⁻¹) 0 0<0 ∧
        (∀i j:Ix3,|(G⁻¹) i.succ j.succ|≤U) ∧
        F.det<0 ∧ m₀≤Real.sqrt (-F.det) ∧ Real.sqrt (-F.det)≤Mt ∧
        0< -(F⁻¹) 0 0 ∧ -(F⁻¹) 0 0≤a ∧ ma≤Real.sqrt (-(F⁻¹) 0 0) ∧
        (∀i:Ix3,|(F⁻¹) i.succ 0|≤|(G⁻¹) i.succ 0|) ∧
        ∀p:SpaceModel, |-(∑i:Ix3,(F⁻¹) i.succ 0*p i)|≤3*‖p‖ ∧
          b*‖p‖^2≤∑i:Ix3,∑j:Ix3,(F⁻¹) i.succ j.succ*p i*p j:=by
  let I:=Icc δ (1:ℝ)
  let M:=c30rTod5CanonicalUnitOuterCartesianModel
  let H:=c30rTod5TrueADMEndH
  let Q:=c30rTod5TrueADMEndQ
  let d s:ℝ:=-(M s).det
  let t s:ℝ:=(Q s)^2/(H s)
  let u s:ℝ:=(H s)⁻¹
  have sm : ∀s∈I,0<s:=fun _ hs=>dp.trans_le hs.1
  have hP(s)(hs:s∈I):0<H s:=by have _:=sm s hs;unfold H c30rTod5TrueADMEndH;positivity
  have qP(s)(hs:s∈I):0<Q s:=by have _:=sm s hs;unfold Q c30rTod5TrueADMEndQ;positivity
  have caps(s)(hs:s∈I):=c30rTod5_the_actual_cartesian_cap_model_has_its_true_affine_time_and_complete_lorentz_sign_at_each_positive_parameter s (sm s hs)
  have MC:ContinuousOn M I:=c30rTod5_the_true_cartesian_outer_canonical_model_is_continuous_on_each_positive_parameter_band δ dp
  have DC:ContinuousOn d I:=(by fun_prop : Continuous (fun A:C30RTod5AnnulusTensor=>-A.det)).comp_continuousOn MC
  have HC:ContinuousOn H I:=by
    have h:(fun s=>M s (Fin.succ (0:Ix3)) (Fin.succ (0:Ix3)))=H:=by
      funext s
      change H s * (1:Matrix Ix3 Ix3 ℝ) 0 0=H s
      simp
    rw [←h]
    exact (continuous_apply (Fin.succ (0:Ix3))).comp_continuousOn ((continuous_apply (Fin.succ (0:Ix3))).comp_continuousOn MC)
  have QC:ContinuousOn Q I:=by
    intro s hs
    have hs₁:1+s≠0:=by have _:=sm s hs;positivity
    unfold Q c30rTod5TrueADMEndQ
    exact (continuousAt_const.mul continuousAt_id).div (continuousAt_const.add continuousAt_id) hs₁ |>.continuousWithinAt
  have TC:ContinuousOn t I:=(QC.pow 2).div HC (fun s hs=>(hP s hs).ne')
  have UC:ContinuousOn u I:=HC.inv₀ (fun s hs=>(hP s hs).ne')
  have dne:I.Nonempty:=⟨δ,le_rfl,d1⟩
  have Ic:IsCompact I:=isCompact_Icc
  obtain ⟨xd,xdI,ld⟩:=Ic.exists_isMinOn dne DC
  obtain ⟨xD,xDI,lD⟩:=Ic.exists_isMaxOn dne DC
  obtain ⟨xt,xtI,lt⟩:=Ic.exists_isMinOn dne TC
  obtain ⟨xT,xTI,lT⟩:=Ic.exists_isMaxOn dne TC
  obtain ⟨xu,xuI,lu⟩:=Ic.exists_isMinOn dne UC
  obtain ⟨xU,xUI,lU⟩:=Ic.exists_isMaxOn dne UC
  have dp₀:0<d xd:=neg_pos.mpr (caps xd xdI).1
  have tp:0<t xt:=div_pos (sq_pos_of_pos (qP xt xtI)) (hP xt xtI)
  have up:0<u xu:=inv_pos.mpr (hP xu xuI)
  have iu (s)(hs:s∈I): (M s)⁻¹=c30rTod5ActualTimeSpatialBlock (-(t s)) ((u s) • (1:Matrix Ix3 Ix3 ℝ)):=by
    rw [c30rTod5_the_canonical_actual_flat_outer_model_has_its_literal_inverse_time_and_radial_screen_slots s (sm s hs)]
    unfold t Q H u
    rw [neg_div]
  have ti (s)(hs:s∈I): -((M s)⁻¹) 0 0=t s:=by rw [iu s hs];change - -t s=t s;ring
  have mi (s)(hs:s∈I)(i:Ix3):((M s)⁻¹) i.succ 0=0:=by rw [iu s hs];rfl
  have sp (s)(hs:s∈I)(i j:Ix3):((M s)⁻¹) i.succ j.succ=if i=j then u s else 0:=by
    rw [iu s hs]
    simp [c30rTod5ActualTimeSpatialBlock,Matrix.one_apply,Matrix.smul_apply]
  let tol:=min 1 (min (u xu/18) (min (t xt/2) (d xd/2)))
  have small:0<tol:=lt_min zero_lt_one (lt_min (by linarith only [up]) (lt_min (by linarith only [tp]) (by linarith only [dp₀])))
  obtain ⟨ε,ep,near⟩:=
    c30rTod5_one_compact_family_of_true_temporal_flat_models_pays_a_uniform_native_det_and_inverse_tolerance_and_contracts_the_actual_mix
      I Ic M MC (fun s hs=>(caps s hs).1) (fun s hs=>(caps s hs).2.1)
      (fun s hs=>(caps s hs).2.2.1) mi (fun s hs=>(caps s hs).2.2.2.1) tol small
  have tmax:0<t xT:=tp.trans_le (lT xtI)
  have umax:0<u xU:=up.trans_le (lU xuI)
  have A:0<1+t xT:=by linarith only [tmax]
  have U:0≤1+u xU:=by linarith only [umax]
  refine ⟨ε,ep,1+t xT,u xu/2,Real.sqrt (d xd/2),Real.sqrt (1+d xD),Real.sqrt (t xt/2),1+u xU,
    A,by linarith only [up],Real.sqrt_pos.mpr (by linarith only [dp₀]),Real.sqrt_nonneg _,
    Real.sqrt_pos.mpr (by linarith only [tp]),U,?_⟩
  intro s hs G χ C M₀ N sy mG F
  have R:=near s hs G χ C N
  have R₀:=near s hs G (0:ℝ) (by norm_num) N
  have e:c30rTod5GenuineNativeTemporalCutoff G (M s) 0=G:=by
    obtain ⟨J,hJ⟩:=mG
    obtain ⟨K,hK⟩:=(caps s hs).2.2.2.1
    exact (c30rTod5_native_physical_annular_switch_has_the_exact_two_endpoints_its_own_lorentz_frame_and_temporal_covector
      G (M s) 0 (by norm_num) (isUnit_iff_ne_zero.mpr R.1.ne) (isUnit_iff_ne_zero.mpr (caps s hs).1.ne)
      sy (caps s hs).2.1 R.2.1 (caps s hs).2.2.1 J K hJ hK).1 rfl
  have data:=c30rTod5_uniform_floors_of_the_true_outer_flat_model_family_pay_the_same_actual_cartesian_flux_prices_after_nonlinear_cutoff
    (M s) (d xd) (d xD) (t xt) (t xT) (u xu) (u s) dp₀ tp up ⟨ld hs,lD hs⟩
    (by rw [ti s hs];exact ⟨lt hs,lT hs⟩) (lu hs) (sp s hs) (mi s hs)
  have I₀:∀i j:Ix3,|(G⁻¹) i.succ j.succ|≤1+u xU:=by
    intro i j
    have J:=R₀.2.2.2.2.2.1 i.succ j.succ
    rw [e,sp s hs i j] at J
    have tv:tol≤1:=min_le_left _ _
    have iu:u s≤u xU:=lU hs
    by_cases ij:i=j
    · rw [if_pos ij] at J
      rw [←sub_add_cancel ((G⁻¹) i.succ j.succ) (u s)]
      exact (abs_add_le _ _).trans (by rw [abs_of_pos (inv_pos.mpr (hP s hs))];linarith only [J,tv,iu])
    · rw [if_neg ij,sub_zero] at J
      linarith only [J,tv,umax]
  have D:=fun p=>data.2.2.2.2.2 F R.2.2.2.2.1 R.2.2.2.2.2.1 p
  have K:=D (0:SpaceModel)
  exact ⟨R.1,R.2.1,I₀,K.1,K.2.1,K.2.2.1,K.2.2.2.1,K.2.2.2.2.1,K.2.2.2.2.2.1,
    R.2.2.2.2.2.2,fun p=>(D p).2.2.2.2.2.2⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_positive_harmonic_outer_model_pays_one_family_wide_cutoff_reserve_and_all_unweighted_elliptic_prices
