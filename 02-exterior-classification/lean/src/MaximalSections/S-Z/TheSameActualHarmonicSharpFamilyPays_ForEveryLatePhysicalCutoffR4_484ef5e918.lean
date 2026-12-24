import C30RTod5TheTrueCanonicalCartesianSpatialBlockSuppliesTheActualLorentzFrameUnderExactlyItsUniformFlatToleranceR4
import C30RTod5TheSameOriginalHarmonicUnitTimeReadsTheActualCanonicalSharpRankBeforeTakingAnyMixedInversePriceR2
import C30RTod5TheSameUnnormalizedOriginalClockHasTheActualInverseShiftInputFromItsOwnFasterCovariantHarmonicMixedRowR4
import C30RTod5GenuineNativeTemporalCutoffHasBothExactPhysicalEndsR3
import C30RSeatSpin.OriginalPhysicalTheSameUnitHarmonicEndKeepsItsTrueCanonicalFourMatrixUniformlyCloseBeforeThePhysicalGraphIsChosenR2

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix MeasureTheory C30RSeatEnds
open Tod3.Recovery Tod3.RestHarmonic Tod3.SpinClifford Tod3.StationaryRicci Tod3.StationaryTransform Tod3.ChartCovariance
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {M V : Type*} [TopologicalSpace M] [TopologicalSpace V]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel V]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ V]
  {H:ClassificationInput (M:=M) (S:=V)} {τ:ℝ}

set_option maxHeartbeats 0 in
/-- At every real positive parameter on a fixed closed band, the same
original exterior chart pays the elliptic flux prices and its faster
inverse mixed row. Both cutoff endpoint identities use the installed
nonlinear ADM switch, not a linear interpolation of four tensors. -/
theorem c30rTod5_the_actual_unit_harmonic_chart_itself_pays_the_true_physical_cutoff_flux_and_fast_inverse_shift_on_the_whole_positive_band
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (unit:N.a=1)(qa:N.electric=Qe.a)(qb:N.magnetic=Qe.b)(qψ:N.twist=Qe.ψ)
    (k:OpenPartialHomeomorph (C30RBase H) SpaceModel)
    (eAF:OpenPartialHomeomorph (C30RBase H) (ℝ×ActualEndUnitSphere))(B:ℝ)
    (AF:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k eAF B)
    (δ:ℝ)(dp:0<δ)(d1:δ≤1):
    let X:=fun z:SpaceTimeModel=>(restMassActualProductChartRead N.product k 1 z).val
    let G:=fun (s:ℝ)(y:SpaceModel)=>restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s) (restTimeWrittenSlice 0 y)
    let M:=c30rTod5CanonicalUnitOuterCartesianModel
    let F:=fun (s ε:ℝ)(y:SpaceModel)=>c30rTod5GenuineNativeTemporalCutoff (G s y) (M s) (Real.smoothTransition ((‖y‖-ε)/ε))
    ∃S a b m₀ Mt ma J:ℝ,1≤S ∧ B≤S ∧ 0<a ∧ 0<b ∧ 0<m₀ ∧ 0≤Mt ∧ 0<ma ∧ 0≤J ∧
      ∀s∈Icc δ 1,∀ε>0,∀y:SpaceModel,S<‖y‖→
        let h:=F s ε y
        (G s y).det<0 ∧ ((G s y)⁻¹) 0 0<0 ∧ h.det<0 ∧ h.transpose=h ∧
        (‖y‖≤ε→h=G s y) ∧ (2*ε≤‖y‖→h=M s) ∧
        (h⁻¹).transpose=h⁻¹ ∧
        m₀≤Real.sqrt (-h.det) ∧ Real.sqrt (-h.det)≤Mt ∧
        0< -(h⁻¹) 0 0 ∧ -(h⁻¹) 0 0≤a ∧ ma≤Real.sqrt (-(h⁻¹) 0 0) ∧
        (∀i:Ix3,|(h⁻¹) i.succ 0|≤J*actualOuterGraphShiftL2Majorant y) ∧
        ∀p:SpaceModel, |-(∑i:Ix3,(h⁻¹) i.succ 0*p i)|≤3*‖p‖ ∧
          b*‖p‖^2≤∑i:Ix3,∑j:Ix3,(h⁻¹) i.succ j.succ*p i*p j:=by
  intro X G M F
  letI:=H.actualOrbitChartedSpace
  obtain ⟨Ra,_,rowA⟩:=c30rTod5_the_same_selected_unit_harmonic_chart_at_its_own_actual_zero_time_writes_the_literal_original_Ernst_and_four_metric N Qe unit qa qb qψ k eAF B AF
  have AF₀:=AF
  obtain ⟨R,BR,RP,RD,KT,SUB,KS,KI,CUT⟩:=AF
  obtain ⟨Rb,A,Bm,Rb1,Ap,Bmp,rowB⟩:=
    c30rTod5_the_original_unnormalized_clock_has_both_flat_cartesian_price_and_fast_covariant_mixed_row_on_its_own_harmonic_tail N R RD RP k KT CUT KI
  obtain ⟨η,ηp,a,b,m₀,Mt,ma,U,ap,bp,m₀p,Mtp,map,Up,price⟩:=
    c30rTod5_the_positive_harmonic_outer_model_pays_one_family_wide_cutoff_reserve_and_all_unweighted_elliptic_prices δ dp d1
  obtain ⟨η₁,η₁p,pre⟩:=c30rTod5_one_true_unrotated_cartesian_time_price_pays_the_same_nonlinear_blend_on_the_whole_closed_positive_band δ dp
  let h:=c30rTod5TrueADMEndH
  let t:=fun s:ℝ=>M s 0 0
  have hpos(s:ℝ)(hs:s∈Icc δ 1):0<h s:=by have _:=dp.trans_le hs.1;unfold h c30rTod5TrueADMEndH;positivity
  have tneg(s:ℝ)(hs:s∈Icc δ 1):t s<0:=by
    have sp:=dp.trans_le hs.1
    have qp:0<c30rTod5TrueADMEndQ s:=by unfold c30rTod5TrueADMEndQ;positivity
    change h s*(-(1/c30rTod5TrueADMEndQ s)^2)<0
    exact mul_neg_of_pos_of_neg (hpos s hs) (neg_lt_zero.mpr (sq_pos_of_pos (one_div_pos.mpr qp)))
  have mc:=c30rTod5_the_true_cartesian_outer_canonical_model_is_continuous_on_each_positive_parameter_band δ dp
  have entry(i j:Ix4):ContinuousOn (fun s=>M s i j) (Icc δ 1):=
    (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn mc)
  have hc:ContinuousOn h (Icc δ 1):=(entry (Fin.succ (0:Ix3)) (Fin.succ (0:Ix3))).congr (fun s _=>by
    change h s=(h s)*(1:Matrix Ix3 Ix3 ℝ) 0 0
    simp)
  have tc:ContinuousOn t (Icc δ 1):=entry 0 0
  obtain ⟨a₀,ha₀,minA⟩:=isCompact_Icc.exists_isMinOn (show (Icc δ (1:ℝ)).Nonempty from ⟨δ,le_rfl,d1⟩) hc
  obtain ⟨t₀,ht₀,maxT⟩:=isCompact_Icc.exists_isMaxOn (show (Icc δ (1:ℝ)).Nonempty from ⟨δ,le_rfl,d1⟩) tc
  let p:=min η (min η₁ (min (h a₀/18) (-(t t₀)/2)))
  have pp:0<p:=lt_min ηp (lt_min η₁p (lt_min (div_pos (hpos a₀ ha₀) (by norm_num))
    (div_pos (neg_pos.mpr (tneg t₀ ht₀)) (by norm_num))))
  obtain ⟨Rc,_,near⟩:=c30rTod2_the_same_unit_ADM_harmonic_writer_has_its_true_four_matrix_uniformly_close_to_the_original_positive_band_model N Qe unit qa qb qψ k eAF B AF₀ δ p dp pp
  let S:=max (max Ra Rb) (max Rc (max B (2*A)))
  have S₁:1≤S:=(le_max_right R 1).trans (Rb1.trans ((le_max_right Ra Rb).trans (le_max_left _ _)))
  let J:=3*U*Bm/(1/2)
  refine ⟨S,a,b,m₀,Mt,ma,J,S₁,(le_max_left B _).trans ((le_max_right Rc _).trans (le_max_right _ _)),ap,bp,m₀p,Mtp,map,by dsimp [J];positivity,?_⟩
  intro s hs ε ep y hy F₀
  have y₁:1<‖y‖:=S₁.trans_lt hy
  have yna:Ra<‖y‖:=((le_max_left Ra Rb).trans (le_max_left _ _)).trans_lt hy
  have ynb:Rb<‖y‖:=((le_max_right Ra Rb).trans (le_max_left _ _)).trans_lt hy
  have ync:Rc<‖y‖:=((le_max_left Rc _).trans (le_max_right _ _)).trans_lt hy
  have ya:2*A<‖y‖:=((le_max_right B _).trans ((le_max_right Rc _).trans (le_max_right _ _))).trans_lt hy
  have yr:0<‖y‖:=zero_lt_one.trans y₁
  let χ:=Real.smoothTransition ((‖y‖-ε)/ε)
  have χI:χ∈Icc (0:ℝ) 1:=⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  have nd:dist (G s y) (M s)<p:=near y ync s hs
  have slot(i j:Ix4):|G s y i j-M s i j|<p:=by
    have v:‖G s y-M s‖<p:=by rwa [←dist_eq_norm]
    have K:= (Matrix.norm_le_iff (norm_nonneg (G s y-M s))).mp (le_rfl : ‖G s y-M s‖≤‖G s y-M s‖) i j
    exact (show |G s y i j-M s i j|≤‖G s y-M s‖ by simpa only [Matrix.sub_apply,Real.norm_eq_abs] using K).trans_lt v
  have spatial(i j:Ix3):|G s y i.succ j.succ-h s*(1:Matrix Ix3 Ix3 ℝ) i j|≤h s/18:=by
    change |G s y i.succ j.succ-M s i.succ j.succ|≤h s/18
    have z:p≤h a₀/18:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    exact (slot _ _).le.trans (z.trans (div_le_div_of_nonneg_right (minA hs) (by norm_num)))
  have time:G s y 0 0<0:=by
    have c:p≤(-(t t₀)/2):=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have z: G s y 0 0 - t s ≤ |G s y 0 0 - t s|:=le_abs_self _
    have md:t s≤t t₀:=maxT hs
    linarith only [z,(slot 0 0).trans_le c,md,tneg t₀ ht₀]
  let g:=restMassActualNativeSpacetimeTensorPull X H.g (restTimeWrittenSlice 0 y)
  let z:=restTimeWrittenSlice 0 y
  let Y:=mfderiv STModel STModel X z
  have ex:G s y=horizontalSharpMetric g stationTime ((1-s)/(1+s)) (c30rSharpFactor Qe s (X z)):=
    (c30rTod5_the_same_native_original_killing_axis_reads_its_actual_canonical_rank_and_no_independent_mixed_columns H Qe (X z) Y (rowA y yna).1 s).symm
  have gs:(G s y).transpose=G s y:=by
    have original:= (rowB y ynb 0).1
    rw [ex]
    ext i j
    have gsym:g j i=g i j:=congrFun (congrFun original i) j
    simp only [horizontalSharpMetric,horizontalSharpBase,Matrix.transpose_apply,Matrix.smul_apply,
      Matrix.sub_apply,rankTerm_slot,smul_eq_mul,gsym]
    ring
  have before:=pre s hs (G s y) (nd.trans_le ((min_le_right _ _).trans (min_le_left _ _))) χ χI
  have raw:=c30rTod5_positive_cartesian_spatial_slots_at_their_true_flat_scale_pay_all_lorentz_legs_before_any_maximal_graph
    (G s y) (h s) (hpos s hs) gs before.1 spatial
  obtain ⟨J₁,hJ₁⟩:=raw.2
  obtain ⟨gd,gt,spatialInv,fd,det₁,det₂,p₁,p₂,p₃,mx,quad⟩:=price s hs (G s y) χ χI (nd.trans_le (min_le_left _ _)) gs ⟨J₁,hJ₁⟩
  have g00:(1/2:ℝ)≤|g 0 0|:=by
    have b₀:|g 0 0+1|≤A/‖y‖:=by
      simpa only [unit,c30rTod5ActualTimeSpatialBlock,Fin.cases_zero,one_pow,sub_neg_eq_add] using (rowB y ynb 0).2.1 0 0
    have e:A/‖y‖<1/2:=(div_lt_iff₀ yr).mpr (by linarith only [ya])
    linarith only [le_abs_self (g 0 0+1),b₀,e,neg_le_abs (g 0 0)]
  have mp:0≤actualOuterGraphShiftL2Majorant y:=by
    rw [actualOuterGraphShiftL2Majorant,indicator_of_mem (show y∈{z:SpaceModel|1<‖z‖} from y₁)]
    exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.log_nonneg y₁.le)
  have fast:∀i:Ix3,|((G s y)⁻¹) i.succ 0|≤J*actualOuterGraphShiftL2Majorant y:=by
    rw [ex] at spatialInv ⊢
    exact (c30rTod5_a_true_stationary_rank_change_keeps_the_original_mixed_to_time_ratios_and_its_actual_inverse_mixed_decay
      g ((1-s)/(1+s)) (c30rSharpFactor Qe s (X z)) (1/2) U Bm (actualOuterGraphShiftL2Majorant y)
      (by norm_num) Up Bmp mp g00 (rowB y ynb 0).2.2
      (by rw [←ex];exact isUnit_iff_ne_zero.mpr gd.ne)
      (by rw [←ex];exact time.ne) spatialInv).2
  have model:=c30rTod5_the_actual_cartesian_cap_model_has_its_true_affine_time_and_complete_lorentz_sign_at_each_positive_parameter s (dp.trans_le hs.1)
  obtain ⟨J₂,hJ₂⟩:=model.2.2.2.1
  have A':=c30rTod5_native_physical_annular_switch_has_the_exact_two_endpoints_its_own_lorentz_frame_and_temporal_covector
    (G s y) (M s) χ χI (isUnit_iff_ne_zero.mpr gd.ne) (isUnit_iff_ne_zero.mpr model.1.ne)
    gs model.2.1 gt model.2.2.1 J₁ J₂ hJ₁ hJ₂
  have z₀(hy:‖y‖≤ε):χ=0:=Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) ep.le)
  have z₁(hy:2*ε≤‖y‖):χ=1:=Real.smoothTransition.one_of_one_le ((le_div_iff₀ ep).mpr (by linarith))
  have fs:F₀.transpose=F₀:=A'.2.2.2.1
  have fi:(F₀⁻¹).transpose=F₀⁻¹:=by rw [Matrix.transpose_nonsing_inv,fs]
  exact ⟨gd,gt,fd,fs,fun hy=>A'.1 (z₀ hy),fun hy=>A'.2.1 (z₁ hy),fi,
    det₁,det₂,p₁,p₂,p₃,fun i=>(mx i).trans (fast i),quad⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_unit_harmonic_chart_itself_pays_the_true_physical_cutoff_flux_and_fast_inverse_shift_on_the_whole_positive_band
