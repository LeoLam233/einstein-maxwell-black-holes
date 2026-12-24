import C30RTod5TheSameOriginalErnstMassMonopolePaysItsNormalizedOpticalRadiusWithAllActualLogarithmicWordsR4
import C30RTod5TheOriginalHarmonicADMTailPaysTheFourPhysicalRawCoefficientSlotsAndAUniformPositiveOpticalRadiusR3
import TOD4_GRAPH_ACTUAL_BARE_RECEIPT_ERNST_U_MAXWELL_ALL_ORIGINAL_CARTESIAN_WORDS_R3
import TOD4_GRAPH_ACTUAL_BARE_RECEIPT_SAME_COMPLEX_ERNST_SMOOTH_ON_FAR_END

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix
open Tod3.RestHarmonic Tod3.SpinClifford Tod3.SwitchedFlux Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators Manifold Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
local notation "V" => SpaceModel

variable {M S:Type*}[TopologicalSpace M][TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

theorem c30rTod5_the_original_ADM_mass_is_the_actual_leading_cylindrical_optical_radius_of_its_same_harmonic_chart
    (N:RestActualOriginalPhysicalEndReceipt H τ)(mp:0<N.sameADMMass):
    let C:=N.A.toPhysicalChart
    let Z:=restTimeWrittenSlice τ
    let ψ:=restMassActualOriginalHarmonicTwist H N.twist N.a N.a0 N.m N.A.inverseChart
    let U:=actualWeakErnstU (fun x=>C.ernst ψ (Z x))
    let f:=fun x=> -C.metric (Z x) 0 0
    let d:=fun x=>Complex.normSq (U x)
    let Λ:=fun x=>Real.sqrt (f x/d x)
    let χ:=fun x=>‖x‖^2/(Λ x)^2
    ∃ R≥1,∃δ>0,∃B≥0,
      ContDiffOn ℝ ∞ Λ (restActualExteriorOpen R) ∧
      ContDiffOn ℝ ∞ χ (restActualExteriorOpen R) ∧
      (∀x:V,R<‖x‖→0<Λ x ∧ δ≤χ x ∧ χ x≤B) ∧
      actualOuterAllCartesianWeightedRates χ 0 actualOuterPureWeight ∧
      actualOuterAllCartesianWeightedRates (fun x=>χ x-N.sameADMMass^2) 1 c30rTod5TruePhysicalLogSquareWeight:=by
  intro C Z ψ U f d Λ χ
  let q:=fun x=>1-f x
  let u:=fun x=>(U x).re
  let v:=fun x=>(U x).im
  let m:=N.sameADMMass
  let b:=max N.cutRadius 0+1
  have b0:0<b:=by dsimp only [b];linarith only [le_max_right N.cutRadius 0]
  have bC:N.cutRadius<b:=by dsimp only [b];linarith only [le_max_left N.cutRadius 0]
  have rawU:=actualOuter_original_receipt_U_Phi_same_ADM_and_both_charge_log_remainders H τ N b bC b0
  have uP:=actualOuter_bare_receipt_same_complex_U_and_Phi_are_smooth_on_the_original_end H τ N
  have qState:(C.state τ (.inl (0,0)))=q:=by
    funext x
    change C.metric (Z x) 0 0-originalRestFlatMetric 0 0=1-(-C.metric (Z x) 0 0)
    have flat:originalRestFlatMetric 0 0= -1:=by norm_num [originalRestFlatMetric]
    rw [flat];ring
  have qRate:actualOuterAllCartesianWeightedRates q 1 actualOuterPureWeight:=by
    rw [←qState]
    exact (actualOuter_same_critical_chart_full_physical_state_and_mixed_rates N.critical N.cutDomain).1 (.inl (0,0))
  obtain ⟨T,T1,A,A0,qa⟩:=qRate []
  obtain ⟨R,R1,κ,kp,_,_,_,_,hR⟩:=
    c30rTod5_the_same_unscaled_adm_fields_pay_their_true_four_weighted_annular_coefficients_and_positive_floors N mp
  let B:=max (max R (max N.cutRadius N.productRadius)) (max T (2*A+1))
  let O:=restActualExteriorOpen B
  have ro:R≤B:=(le_max_left _ _).trans (le_max_left _ _)
  have B1:1≤B:=R1.trans ro
  have bc:N.cutRadius≤B:=(le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have bp:N.productRadius≤B:=(le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have qt:T≤B:=(le_max_left _ _).trans (le_max_right _ _)
  have atq:2*A+1≤B:=(le_max_right _ _).trans (le_max_right _ _)
  have box(x:V)(hx:B<‖x‖):(1/2:ℝ)≤f x ∧ f x≤2:=by
    have rr:0<‖x‖:=zero_lt_one.trans (B1.trans_lt hx)
    have qa0:|q x|≤A/‖x‖:=by
      simpa only [restTrueCartesianIterated,List.length_nil,zero_add,actualOuterPureWeight,mul_one,pow_one]
        using qa x (qt.trans_lt hx)
    have rr2:2*A<‖x‖:=by have h:=atq.trans_lt hx;linarith only [h]
    have sm:A/‖x‖≤1/2:=(div_le_iff₀ rr).2 (by linarith only [rr2])
    have val:=abs_le.mp (qa0.trans sm)
    change -(1/2:ℝ)≤1-f x ∧ 1-f x≤1/2 at val
    exact ⟨by linarith only [val.2],by linarith only [val.1]⟩
  have fs:ContDiffOn ℝ ∞ f O:=
    ((C.metricSmooth 0 0).comp (actualOuter_same_rest_time_cut_has_true_smooth_affine_inclusion τ).contDiffOn
      (fun x hx=>N.cutDomain x (bc.trans_lt hx))).neg
  have us:ContDiffOn ℝ ∞ u O:=
    Complex.reCLM.contDiff.comp_contDiffOn (uP.1.mono (fun x hx=>bp.trans_lt hx))
  have vs:ContDiffOn ℝ ∞ v O:=
    Complex.imCLM.contDiff.comp_contDiffOn (uP.1.mono (fun x hx=>bp.trans_lt hx))
  let χ₀:=c30rTod5OpticalMassCylinderRatio u v f
  obtain ⟨χS,χp,χr⟩:=
    c30rTod5_the_literal_complex_Ernst_mass_monopole_owns_the_full_graded_normalized_optical_radius u v f m B 2 B1
      (by norm_num) us vs fs box ((actualOuter_same_remainder_log_rate_conversion _ 2).2 rawU.1)
      ((actualOuter_same_remainder_log_rate_conversion _ 2).2 rawU.2.1) qRate
  have lp(x:V)(hx:x∈O):0<Λ x:=(hR x (ro.trans_lt hx)).2.2.2.2.2.2.2.1
  have lb(x:V)(hx:x∈O):Λ x≤κ*‖x‖:=(hR x (ro.trans_lt hx)).2.2.2.2.2.2.2.2
  have ds:ContDiffOn ℝ ∞ d O:=((us.pow 2).add (vs.pow 2)).congr
    (fun x _=>by dsimp only [d,u,v];rw [Complex.normSq_apply];ring)
  have f0(x:V)(hx:x∈O):0<f x:=(by norm_num:(0:ℝ)<1/2).trans_le (box x hx).1
  have d0(x:V)(hx:x∈O):0<d x:=by
    have h:d x≠0:=by
      intro dd
      have l:=lp x hx
      change 0<Real.sqrt (f x/d x) at l
      rw [dd,div_zero,Real.sqrt_zero] at l
      exact (lt_irrefl (0:ℝ)) l
    exact lt_of_le_of_ne (Complex.normSq_nonneg _) h.symm
  have ls:ContDiffOn ℝ ∞ Λ O:=
    (fs.div ds (fun x hx=>(d0 x hx).ne')).sqrt (fun x hx=>(div_pos (f0 x hx) (d0 x hx)).ne')
  have eq:EqOn χ₀ χ O:=by
    intro x hx
    have dd:d x=u x^2+v x^2:=by dsimp only [d,u,v];rw [Complex.normSq_apply];ring
    change ‖x‖^2*(u x^2+v x^2)/f x=‖x‖^2/(Real.sqrt (f x/d x))^2
    rw [Real.sq_sqrt (div_pos (f0 x hx) (d0 x hx)).le,←dd]
    field_simp [(f0 x hx).ne',(d0 x hx).ne']
  have cp:actualOuterAllCartesianWeightedRates χ 0 actualOuterPureWeight:=
    actualOuter_same_weighted_word_rate_congr_on_end B χ₀ χ 0 _ eq χp
  have cr:actualOuterAllCartesianWeightedRates (fun x=>χ x-m^2) 1 c30rTod5TruePhysicalLogSquareWeight:=
    actualOuter_same_weighted_word_rate_congr_on_end B (fun x=>χ₀ x-m^2) (fun x=>χ x-m^2) 1 _
      (fun x hx=>congrArg (fun y:ℝ=>y-m^2) (eq hx)) χr
  obtain ⟨D,D1,Ca,Ca0,range⟩:=cp []
  let R':=max B D
  have rb:B≤R':=le_max_left _ _
  have rd:D≤R':=le_max_right _ _
  have inside:restActualExteriorOpen R'⊆O:=by
    intro x hx
    change R'<‖x‖ at hx
    exact rb.trans_lt hx
  refine ⟨R',B1.trans rb,1/κ^2,by positivity,Ca,Ca0,ls.mono inside,(χS.congr (fun x hx=>(eq hx).symm)).mono inside,?_,cp,cr⟩
  intro x hx
  have hr:x∈O:=inside hx
  have lp0:=lp x hr
  have range0:|χ x|≤Ca:=by
    simpa only [restTrueCartesianIterated,List.length_nil,zero_add,actualOuterPureWeight,mul_one,pow_zero,div_one]
      using range x (rd.trans_lt hx)
  refine ⟨lp0,?_,(le_abs_self _).trans range0⟩
  change 1/κ^2≤‖x‖^2/(Λ x)^2
  refine (le_div_iff₀ (pow_pos lp0 2)).2 ?_
  calc
    _ ≤ (1/κ^2)*(κ*‖x‖)^2:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lp0.le (lb x hr) 2) (by positivity)
    _ = _ := by rw [mul_pow,←mul_assoc,one_div,inv_mul_cancel₀ (pow_ne_zero _ kp.ne'),one_mul]

#print axioms c30rTod5_the_original_ADM_mass_is_the_actual_leading_cylindrical_optical_radius_of_its_same_harmonic_chart
end
end EMClassification.Tod4
