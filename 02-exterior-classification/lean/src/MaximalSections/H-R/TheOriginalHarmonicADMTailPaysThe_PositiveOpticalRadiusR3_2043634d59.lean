import C30RTod5TheUnscaledOriginalHarmonicErnstAndADMWordsSupplyItsOwnOpticalContactTailR5
import TOD4_TOD5_GRAPH_ACTUAL_ORIGINAL_ORBIT_NEAR_FLAT_MATRIX_POSITIVE_CHAMBER_R4

namespace EMClassification.Tod4
open Set Filter Function Matrix Metric
open Tod3.RestHarmonic Tod3.SpinClifford Tod3.SwitchedFlux Tod3.StationaryRicci
open scoped Topology ContDiff Matrix Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000

variable {M S:Type*}[TopologicalSpace M][TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

/-- The affine rescalings use only four genuine old optical
coefficients. In particular the growing reciprocal lapse is
reconstructed from the positive scaled (0,0) orbit slot. -/
theorem c30rTod5_the_same_unscaled_adm_fields_pay_their_true_four_weighted_annular_coefficients_and_positive_floors
    (N:RestActualOriginalPhysicalEndReceipt H τ)(mp:0<N.sameADMMass):
    let C:=N.A.toPhysicalChart
    let Z:=restTimeWrittenSlice τ
    let ψ:=restMassActualOriginalHarmonicTwist H N.twist N.a N.a0 N.m N.A.inverseChart
    let U:=actualWeakErnstU (fun x=>C.ernst ψ (Z x))
    let f:=fun x=> -C.metric (Z x) 0 0
    let d:=fun x=>Complex.normSq (U x)
    let Λ:=fun x=>Real.sqrt (f x/d x)
    let σ:=fun x=>f x/((1-f x)*Λ x)
    let γ:=fun x=>restActualPhysicalOrbitMetric C.metric (Z x)
    let θ:=fun x=>restActualPhysicalOrbitShift C.metric (Z x)
    let a:=fun x=>γ x 0 0/(Λ x)^2
    ∃ R≥1,∃κ>0,
      (∀i j,ContDiffOn ℝ ∞ (fun x=>γ x i j) (restActualExteriorOpen R) ∧
        actualOuterAllCartesianWeightedRates (fun x=>γ x i j) 0 actualOuterPureWeight) ∧
      (ContDiffOn ℝ ∞ a (restActualExteriorOpen R) ∧ actualOuterAllCartesianWeightedRates a 2 actualOuterPureWeight) ∧
      (ContDiffOn ℝ ∞ σ (restActualExteriorOpen R) ∧ actualOuterAllCartesianWeightedRates σ 0 actualOuterPureWeight) ∧
      (∀i,ContDiffOn ℝ ∞ (fun x=>θ x i) (restActualExteriorOpen R) ∧
        actualOuterAllCartesianWeightedRates (fun x=>θ x i) 2 actualOuterLogWeight) ∧
      ∀x:SpaceModel,R<‖x‖→ (γ x).transpose=γ x ∧ (1/2:ℝ)≤γ x 0 0 ∧
        (1/2:ℝ)≤(γ x).det ∧ (γ x).det≤2 ∧
        (∀ i j,|((γ x)⁻¹) i j|≤2) ∧
        (∀ v:SpaceModel,(1/2:ℝ)*‖v‖^2≤(fun i=>v i) ⬝ᵥ ((γ x)⁻¹ *ᵥ (fun i=>v i))) ∧
        (1/8:ℝ)≤σ x ∧ 0<Λ x ∧ Λ x≤κ*‖x‖:=by
  intro C Z ψ U f d Λ σ γ θ a
  obtain ⟨Rbg,Rbg1,_,_,_,abg,sbg,tbg⟩:=
    Tod3.C30RSeatFlux.the_same_unscaled_ordinary_ADM_receipt_supplies_all_weighted_native_words_of_its_original_optical_background_slope_and_orbit_shift H τ N mp
  obtain ⟨Rm,Rm1,_,_,_,_,_,_,_,_,_,_,_,_,back⟩:=
    c30rTod5_the_original_unscaled_harmonic_ernst_tail_already_supplies_its_every_optical_contact_background_slot H τ N mp
  obtain ⟨Rγ,J,J0,γray⟩:=rest_actual_same_physical_orbit_gamma_log_first_jet N.critical N.cutDomain
  obtain ⟨δ,δ0,K⟩:=actualOuter_actual_orbit_matrix_has_fixed_flat_positive_open_room
  let μ:=N.sameADMMass
  let κ:=2/μ
  have κ0:0<κ:=div_pos (by norm_num) mp
  let r0:=max N.cutRadius 0+1
  have r0p:0<r0:=by dsimp only [r0];linarith only [le_max_right N.cutRadius 0]
  have r0c:N.cutRadius<r0:=by dsimp only [r0];linarith only [le_max_left N.cutRadius 0]
  let Lf:=Filter.comap (fun x:SpaceModel=>‖x‖) atTop
  have tend:Tendsto (fun x=>Λ x/‖x‖) Lf (𝓝 μ⁻¹):=
    (EMClassification.Tod3.SpinEnd.actual_spin_the_original_input_itself_provides_the_reciprocal_ADM_mass_lapse_uniformly_on_its_whole_physical_Cartesian_end_without_rescaling_the_spacetime
      H τ N mp r0 r0c r0p (id:SpaceModel→SpaceModel) tendsto_comap).1
  have κb:μ⁻¹<κ:=by
    change μ⁻¹<2/μ
    rw [←one_div]
    exact div_lt_div_of_pos_right (by norm_num) mp
  obtain ⟨RΛ,Lb⟩:=eventually_atTop.mp (eventually_comap.mp (tend.eventually_le_const κb))
  let R:=max (max Rbg Rm) (max Rγ (max RΛ (max (J/δ) (2*J))))
  have bg:Rbg≤R:=(le_max_left _ _).trans (le_max_left _ _)
  have rm:Rm≤R:=(le_max_right _ _).trans (le_max_left _ _)
  have rr:Rγ≤R:=(le_max_left _ _).trans (le_max_right _ _)
  have ra:RΛ≤R:=(le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have rj:J/δ≤R:=(le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have rj₂:2*J≤R:=(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have R1:1≤R:=Rm1.trans rm
  let O:=restActualExteriorOpen R
  have oB:O⊆restActualExteriorOpen Rbg:=fun _ z=>bg.trans_lt z
  have realZ:MapsTo Z O N.V:=fun x hx=>(back x (rm.trans_lt hx)).1.1
  have zS:ContDiffOn ℝ ∞ Z O:=(actualOuter_same_rest_time_cut_has_true_smooth_affine_inclusion τ).contDiffOn
  have gS(i j:Ix4):ContDiffOn ℝ ∞ (fun x=>C.metric (Z x) i j) O:=
    (C.metricSmooth i j).comp zS realZ
  have gam(i j:Ix3):ContDiffOn ℝ ∞ (fun x=>γ x i j) O:=
    (((gS 0 0).neg.mul (gS i.succ j.succ)).add ((gS 0 i.succ).mul (gS 0 j.succ)))
  have gRate(i j:Ix3):actualOuterAllCartesianWeightedRates (fun x=>γ x i j) 0 actualOuterPureWeight:=by
    let E:=originalRestFlatMetric i.succ j.succ
    let F:=fun x=>γ x i j-E
    have log:actualOuterAllCartesianWeightedRates F 2 actualOuterLogWeight:=
      actualOuter_same_original_harmonic_orbit_metric_flat_defect_has_all_log_words N.critical N.cutDomain i j
    have pure₁:=actualOuter_same_log_weight_can_pay_previous_pure_order F 1 log
    have pure₀:=actualOuter_same_pure_weight_can_weaken_order F 0 1 (by decide) pure₁
    have sum:=actualOuter_same_weighted_word_rate_add_on_end R F (fun _=>E) 0 _
      ((gam i j).sub contDiffOn_const) contDiffOn_const pure₀
      (actualOuter_same_constant_has_pure_order_zero E)
    exact actualOuter_same_weighted_word_rate_congr_on_end R (fun x=>F x+E) _ 0 _
      (fun x _=>sub_add_cancel _ _) sum
  have sEq:σ=(fun y=>f y/((1+C.metric (Z y) 0 0)*Λ y)):=by
    funext y
    change (-C.metric (Z y) 0 0)/((1-(-C.metric (Z y) 0 0))*Λ y)=_
    rw [sub_neg_eq_add]
  have sS:ContDiffOn ℝ ∞ σ O:=by rw [sEq];exact sbg.1.mono oB
  have sW:actualOuterAllCartesianWeightedRates σ 0 actualOuterPureWeight:=by rw [sEq];exact sbg.2
  refine ⟨R,R1,κ,κ0,fun i j=>⟨gam i j,gRate i j⟩,⟨((abg 0 0).1).mono oB,(abg 0 0).2⟩,
    ⟨sS,sW⟩,fun i=>⟨(tbg i).1.mono oB,
      actualOuter_same_original_harmonic_orbit_shift_has_all_order_two_log_words N.critical N.cutDomain i⟩,?_⟩
  intro x hx
  have rp:0<‖x‖:=zero_lt_one.trans (R1.trans_lt hx)
  have close(i j:Ix3):|γ x i j-(1:Matrix Ix3 Ix3 ℝ) i j|≤J/‖x‖:=by
    have d:|γ x i j-(1:Matrix Ix3 Ix3 ℝ) i j|≤J*((1+Real.log ‖x‖)/‖x‖^2):=by
      simpa only [γ,C,Z,restActualOrbitDelta,Matrix.one_apply] using (γray x (rr.trans_lt hx) i j).1
    refine d.trans ?_
    calc
      _≤J*(‖x‖/‖x‖^2):=mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (by linarith only [Real.log_le_sub_one_of_pos rp]) (sq_nonneg _)) J0
      _=_:=by field_simp [rp.ne']
  have distgamma:dist (fun i j=>γ x i j) (fun i j=>(1:Matrix Ix3 Ix3 ℝ) i j)≤δ:=by
    rw [dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg δ0.le).2
    intro i
    apply (pi_norm_le_iff_of_nonneg δ0.le).2
    intro j
    change |γ x i j-(1:Matrix Ix3 Ix3 ℝ) i j|≤δ
    exact (close i j).trans ((div_le_iff₀ rp).2 (by
      have h: J≤‖x‖*δ:=(div_le_iff₀ δ0).1 (rj.trans hx.le)
      simpa only [mul_comm] using h))
  have own:(Matrix.of (fun i j=>γ x i j))=γ x:=Matrix.ext (fun _ _=>rfl)
  obtain ⟨det₀,det₁,inv,quad⟩:=K _ distgamma
  rw [own] at det₀ det₁ inv quad
  have sym:(γ x).transpose=γ x:=by
    ext i j
    have sy:=congrArg (fun B:Matrix Ix4 Ix4 ℝ=>B i.succ j.succ) (C.symmetric (Z x))
    change (C.metric (Z x)) j.succ i.succ=(C.metric (Z x)) i.succ j.succ at sy
    change f x*(C.metric (Z x)) j.succ i.succ+(C.metric (Z x)) 0 j.succ*(C.metric (Z x)) 0 i.succ=
      f x*(C.metric (Z x)) i.succ j.succ+(C.metric (Z x)) 0 i.succ*(C.metric (Z x)) 0 j.succ
    rw [sy]
    ring
  have g₀:(1/2:ℝ)≤γ x 0 0:=by
    have low:|γ x 0 0-(1:Matrix Ix3 Ix3 ℝ) 0 0|≤(1/2:ℝ):=(close 0 0).trans
      ((div_le_iff₀ rp).2 (by linarith only [rj₂.trans hx.le]))
    have l:-(1/2:ℝ)≤γ x 0 0-(1:Matrix Ix3 Ix3 ℝ) 0 0:=(abs_le.mp low).1
    rw [Matrix.one_apply_eq] at l
    linarith only [l]
  have iB(i j:Ix3):|((γ x)⁻¹) i j|≤2:=by
    have f0:|(1:Matrix Ix3 Ix3 ℝ) i j|≤1:=by by_cases t:i=j <;> simp [Matrix.one_apply,t]
    calc
      _=|((γ x)⁻¹) i j-(1:Matrix Ix3 Ix3 ℝ) i j+(1:Matrix Ix3 Ix3 ℝ) i j|:=by congr 1;ring
      _≤|((γ x)⁻¹) i j-(1:Matrix Ix3 Ix3 ℝ) i j|+|(1:Matrix Ix3 Ix3 ℝ) i j|:=abs_add_le _ _
      _≤_:=by linarith only [inv i j,f0]
  have QB(v:SpaceModel):(1/2:ℝ)*‖v‖^2≤(fun i=>v i) ⬝ᵥ ((γ x)⁻¹ *ᵥ (fun i=>v i)):=by
    rw [EuclideanSpace.norm_sq_eq]
    simpa only [Real.norm_eq_abs,sq_abs] using quad (fun i=>v i)
  have kx:=back x (rm.trans_lt hx)
  have lm:0<Λ x:=zero_lt_one.trans_le kx.2.1.1
  have lamB:Λ x≤κ*‖x‖:=(div_le_iff₀ rp).mp (Lb ‖x‖ (ra.trans hx.le) x rfl)
  exact ⟨sym,g₀,det₀,det₁,iB,QB,kx.2.2.1.2.2,lm,lamB⟩

#print axioms c30rTod5_the_same_unscaled_adm_fields_pay_their_true_four_weighted_annular_coefficients_and_positive_floors
end
end EMClassification.Tod4

