import C30RTod5TheOneTrueUncutOldMaximalSectionSuppliesItsActualHarmonicLogRoofWithItsOwnSmoothFutureNormalAndZeroGeometricGaugeR3
import C30RTod5TheActualHarmonicLogBufferRetainsTheOriginalPhysicalLorentzCoframeOfThatVerySameADMSliceR2
import C30RTod5TheTrueCentralAffineTimeObserverConvertsItsActualAngleToBothNativeSlopeAndPressurePricesR2
import C30RTod5TheSameActualOldHarmonicTensorSuppliesItsTrueUniformOpenWeightedLogWallOnEveryNativeFarRatioBoxR3
import C30RTod5TheSamePhysicalOldHarmonicLogComparisonCenterCarriesTheOriginalUnscaledGraphPressureAndItsOwnNormalR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric C30RSeatEnds
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.SpinClifford Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel

variable {M S:Type*}[TopologicalSpace M][TopologicalSpace S][ChartedSpace E M][ChartedSpace V S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

/-- On every late true harmonic point the *same* old maximal graph
pays an interior normal angle, hence a uniform positive pressure and
gradient bound in the original Cartesian coordinates. No boundary
angle, second derivative, or artificial exterior graph is required. -/
theorem c30rTod5_the_same_bounded_old_uncut_maximal_graph_has_one_native_cartesian_gradient_bound_and_strict_pressure_floor_on_its_entire_harmonic_end
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (k:OpenPartialHomeomorph Q V)(r:ℝ)(eAF:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))
    (AF:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k eAF r)
    (T:M→ℝ)(Tread:∀p:H.actualOutsideOpen,N.product.symm p=(T p.val,H.actualOrbitProjection p))
    (u:Q→ℝ)(r₀ B:ℝ)(B0:0≤B)
    (height:∀y∈k.target,r₀<‖y‖→|u (k.symm y)|≤B):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let v:=fun q:V=>N.a*u (k.symm q)
    let g:Cov2:=fun z=>N.A.toPhysicalChart.metric (restTimeWrittenSlice τ (actualAxisRepack z).2)
    ContMDiff CutModel RModel ∞ u →
    (∀p:Q,c30rTod5CofinalNativeMaximalAt N Qe 1 p (c30rNativeHeight H u p)) →
    ∃S≥1,∃P>0,∃J≥0,∀q:V,S<‖q‖→
      (∀i:Ix3,|fderiv ℝ v q (endUnitAxis i)|≤J) ∧
      P≤stationaryGraphPressure g (actualGraphVerticalPhysicalSlope v) (actualGraphTiltedRepackImmersion v q):=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro v g uc law
  let K:=c30rTod5ClosedRectangularPhysicalComparisonBox 2 18 18
  let O:=c30rTod5HarmonicComparisonOpenSpatialBox
  let W:=c30rTod5HarmonicComparisonOpenSpacetimeBox
  let φ:=c30rTod5TrueRectangularLogWallClock (1/4) (1/4) ((1:ℝ)+1)
  obtain ⟨S₀,S₀p,a,b,C,L,a₀,b₀,C₀,Lp,res⟩:=
    c30rTod5_the_same_original_harmonic_ADM_metric_pays_the_complete_actual_weighted_log_wall_reserve_on_every_sufficiently_far_real_center H τ N
  obtain ⟨S₁,S₁p,A,A₀,prices⟩:=
    c30rTod5_the_same_true_ADM_receipt_pays_one_joint_Ctwo_metric_error_before_any_logarithmic_or_graph_rechart H τ N
  obtain ⟨M,M₁,central⟩:=
    c30rTod5_the_actual_nondegenerate_rectangular_maximal_graph_pays_its_true_central_time_angle_without_a_boundary_slope
      1 (1/4) (1/4) a b C L zero_le_one (by norm_num) (by norm_num) a₀ b₀ C₀ Lp
  let R:=max (max r r₀) 0
  let D:=N.a*B
  let S:=S₀+S₁+2*R+128*D+2*A+1
  let P:ℝ:=(2*M*(Real.sqrt L)⁻¹)⁻¹^2
  let J:ℝ:=M*Real.sqrt a/(1/2)
  have Rp:0≤R:=le_max_right _ _
  have Dp:0≤D:=mul_nonneg N.a0.le B0
  have Mpos:0<M:=zero_lt_one.trans_le M₁
  have Pp:0<P:=sq_pos_of_pos (inv_pos.mpr
    (mul_pos (mul_pos (by norm_num) Mpos) (inv_pos.mpr (Real.sqrt_pos.mpr Lp))))
  have Jp:0≤J:=by dsimp [J]; positivity
  refine ⟨S,by dsimp [S];linarith, P,Pp,J,Jp,?_⟩
  intro q qLate
  have S0:S₀<‖q‖:=by dsimp [S] at qLate;linarith
  have S1:S₁<‖q‖:=by dsimp [S] at qLate;linarith
  have qp:0<‖q‖:=zero_lt_one.trans (S₀p.trans_lt S0)
  let ε:=‖q‖/128
  have ep:0<ε:=div_pos qp (by norm_num)
  have Hsmall:N.a*B≤ε:=by
    apply (le_div_iff₀ (by norm_num:(0:ℝ)<128)).mpr
    change D*128≤‖q‖
    dsimp [S] at qLate
    linarith
  let h:=fun x:V=>N.a*u (k.symm (actualGraphOuterDilation q ε
    (c30rTod5HarmonicLogSpatialReceiver (actualAxisRepack.symm (0,x)))))/ε
  let B₁:=fun y:V=>N.A.toPhysicalChart.metric (restTimeWrittenSlice τ y)
  let G:=c30rTod5HarmonicLogWrittenMetric (fun y=>B₁ (actualGraphOuterDilation q ε y))
  let j:=actualGraphTiltedRepackImmersion h
  let x:=endUnitAxis (0:Ix3)
  let z:=j x
  let Y:=c30rTod5HarmonicLogSpatialReceiver
  obtain ⟨_,rad,into,Wo,Oo,WK,K17,_⟩:=
    c30rTod5_the_true_old_harmonic_log_box_sits_inside_the_actual_cartesian_buffer_and_receives_its_same_small_height_graph
      (fun _:V=>0) (fun _ _=>by norm_num)
  have normLower(y:V)(Y:y∈ball (0:V) 64):R<‖actualGraphOuterDilation q ε y‖:=by
    have hY:‖y‖<64:=by simpa only [mem_ball,dist_zero_right] using Y
    have Eq:q=actualGraphOuterDilation q ε y-ε • y:=by
      change q=q+ε • y-ε • y
      abel
    have tri:‖q‖≤‖actualGraphOuterDilation q ε y‖+ε*‖y‖:=by
      conv_lhs => rw [Eq]
      simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos ep] using norm_sub_le (actualGraphOuterDilation q ε y) (ε • y)
    have qs:R<‖q‖/2:=by dsimp [S] at qLate;linarith
    have eY:ε*‖y‖<‖q‖/2:=(mul_lt_mul_of_pos_left hY ep).trans_eq (by dsimp [ε];ring)
    linarith
  have Rr:r≤R:=(le_max_left r r₀).trans (le_max_left _ _)
  have Rh:r₀≤R:=(le_max_right r r₀).trans (le_max_left _ _)
  have far(z:E)(Z:z∈W):r<‖actualGraphOuterDilation q ε (Y z)‖:=
    Rr.trans_lt (normLower _ (into (WK Z)))
  have yfar(z:E)(Z:z∈W):r₀<‖actualGraphOuterDilation q ε (Y z)‖:=
    Rh.trans_lt (normLower _ (into (WK Z)))
  have yy(x:V)(X:x∈O):actualAxisRepack.symm ((0:ℝ),x)∈W:=by
    change (0:ℝ)∈Ioo (-2:ℝ) 2 ∧ x∈O
    exact ⟨by constructor <;> norm_num,X⟩
  have target:=((c30rTod5_the_matched_old_ADM_product_reads_its_true_centered_log_metric_and_clock_throughout_one_actual_four_dimensional_buffer
    N k eAF r AF T Tread q ε ep W Wo (fun _ Z=>rad _ (WK Z)) far)).2
  have originalHeight(x:V)(X:x∈O):
      |u (k.symm (actualGraphOuterDilation q ε (Y (actualAxisRepack.symm (0,x)))))|≤B:=
    height _ (target _ (yy x X)).1 (yfar _ (yy x X))
  obtain ⟨hS,hB,jW,_⟩:=
    c30rTod5_the_actual_old_harmonic_log_graph_is_the_same_original_stationary_section_at_every_point_of_the_true_comparison_buffer
      N k r eAF AF T Tread u uc q ε ep far B B0 originalHeight Hsmall
  obtain ⟨GS,GSym,GR⟩:=res q S0
  have unit(z:E)(Z:z∈W):IsUnit (G z).det:=isUnit_iff_ne_zero.mpr (GR z (WK Z)).1.ne
  have lor(z:E)(Z:z∈W):∃ I:E≃L[ℝ]E,∀u v,chartB G z u v=graphMinkowskiPair (I u) (I v):=
    c30rTod5_the_genuine_harmonic_log_comparison_box_keeps_the_original_ADM_lorentz_coframe_under_its_actual_ratio_differential
      N k eAF r AF q ε z (far z Z) (unit z Z).ne_zero
  obtain ⟨n,ns,geom⟩:=c30rTod5_the_same_uncut_old_section_pays_its_own_true_maximal_harmonic_log_roof_and_its_measured_future_normal
    N Qe k r eAF AF T Tread u q ε ep uc law far hB GS (fun z Z=>(GR z (WK Z)).1) GSym
  have ax(i j:Ix4)(p:E):chartB G p (eAxis i) (eAxis j)=G p i j:=by simp [chartB_eval,eAxis]
  have full(q:V)(hq:q∈O):chartB G (j q) (n q) (n q)= -1 ∧
      (∀r,chartB G (j q) (n q) (fderiv ℝ j q r)=0) ∧
      actualGraphImmersionMaximalGauge G j n q=0 ∧
      chartB G (j q) (eAxis 0) (eAxis 0)<0 ∧ chartB G (j q) (n q) (eAxis 0)<0:=by
    have p:=geom q hq
    exact ⟨p.1,p.2.1,p.2.2.1,by rw [ax];exact (GR _ (WK (jW hq))).2.1,p.2.2.2⟩
  let K₁:={v:V| |c30rTod5FiniteComparisonLog 17 v|≤17 ∧ |v 1|≤17 ∧ |v 2|≤17}
  obtain ⟨_,_,_,_,_,_,read,_,_⟩:=
    c30rTod5_the_same_smooth_local_maximal_graph_needs_no_height_and_angle_extension_inside_its_actual_positive_ray_box
      17 17 (by norm_num) (by norm_num)
  have sub:K₁⊆O:=by
    intro x X
    have b:=(read x).mp X
    refine ⟨⟨(Real.exp_lt_exp.mpr (by norm_num:(-18:ℝ)< -17)).trans_le b.1.1,
      b.1.2.trans_lt (Real.exp_lt_exp.mpr (by norm_num:(17:ℝ)<18))⟩,
      ⟨by linarith only [b.2.1.1],by linarith only [b.2.1.2]⟩,
      ⟨by linarith only [b.2.2.1],by linarith only [b.2.2.2]⟩⟩
  have x0:x 0=1:=by simp [x,endUnitAxis]
  have x1:x 1=0:=by simp [x,endUnitAxis]
  have x2:x 2=0:=by simp [x,endUnitAxis]
  have xK:x∈K₁:=(read x).mpr (by
    rw [x0,x1,x2]
    refine ⟨⟨?_,?_⟩,by constructor <;> norm_num,by constructor <;> norm_num⟩
    · simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (show -(17:ℝ)≤0 by norm_num)
    · simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (show (0:ℝ)≤17 by norm_num))
  have xO:x∈O:=sub xK
  have zW:z∈W:=jW xO
  have angle:-chartB G z (n x) (graphActualTemporalObserver G (axisRead 0) z)≤M:=by
    have c:=central G O W h n
    have size:(1:ℝ)+(2*1+2)/(1/4)=17:=by norm_num
    simp only [size] at c
    exact c Oo Wo sub (fun z Z=>rad z (WK Z)) GS unit GSym lor
      (fun z Z=>Lp.trans_le ((GR z (WK Z)).2.2.hL)) hS ns jW
      (fun y Y=>hB y (sub Y)) full (fun z Z=>(GR z (WK (K17 Z))).2.2) x x0 x1 x2
  have Vc:fderiv ℝ φ z=axisRead 0:=
    (c30rTod5_the_true_physical_rectangular_wall_has_its_exact_log_radial_and_two_angular_covector_components
      1 (1/4) (1/4) zero_le_one (by norm_num) (by norm_num) z (rad z (WK zW))).2.2.2.2.2.2 x0 x1 x2
  have cov:graphActualClockCovector φ z=graphActualClockCovector (axisRead 0) z:=by
    funext i
    change fderiv ℝ φ z (eAxis i)=fderiv ℝ (axisRead 0) z (eAxis i)
    rw [Vc,(axisRead 0).fderiv]
  have low:L≤graphActualClockSquare G (axisRead 0) z:=by
    have h: L≤graphActualClockSquare G φ z:=(GR z (WK zW)).2.2.hL
    unfold graphActualClockSquare graphActualClockGradient at h ⊢
    rwa [cov] at h
  obtain ⟨AR,Rr',RP,RD,kt,_,_,ki,cut⟩:=AF
  have qK:q∈k.target:=by
    rw [kt]
    have rQ:r<‖q‖:=lt_of_le_of_lt Rr (by dsimp [S] at qLate;linarith)
    exact Rr'.trans rQ
  have vs:ContDiffOn ℝ ∞ v k.target:=
    contDiffOn_const.mul (contMDiffOn_iff_contDiffOn.mp ((uc.contMDiffOn (s:=Set.univ)).comp ki (fun _ _=>mem_univ _)))
  have vq:DifferentiableAt ℝ v q:=(vs.contDiffAt (k.open_target.mem_nhds qK)).differentiableAt (by simp)
  have hh:h=(fun y:V=>ε⁻¹*v (q+ε • Y (actualAxisRepack.symm (0,y)))):=by
    funext y
    change N.a*u (k.symm (q+ε • Y (actualAxisRepack.symm (0,y))))/ε=
      ε⁻¹*(N.a*u (k.symm (q+ε • Y (actualAxisRepack.symm (0,y)))))
    rw [div_eq_mul_inv,mul_comm]
  have hwrite:=c30rTod5_the_actual_old_harmonic_center_preserves_its_complete_physical_metric_conormal_and_native_pressure_in_the_original_Cartesian_graph
    B₁ v q ε ep vq
  dsimp only at hwrite
  rw [←hh] at hwrite
  have read00:G z 0 0=B₁ q 0 0:=by
    have R:G z=g (actualGraphTiltedRepackImmersion v q):=hwrite.1
    rw [R]
    change B₁ (actualAxisRepack (actualAxisRepack.symm (v q,q))).2 0 0=_
    rw [actualAxisRepack.apply_symm_apply]
  have err:=((prices q S1).2.2 (0:V) (by simp) 0 0).1
  change |N.A.toPhysicalChart.metric (restTimeWrittenSlice τ (actualGraphOuterDilation q ε 0)) 0 0-
    originalRestFlatMetric 0 0|≤A/‖q‖ at err
  rw [show actualGraphOuterDilation q ε (0:V)=q by change q+ε • (0:V)=q;simp] at err
  have err0:|B₁ q 0 0+1|≤A/‖q‖:=by
    have g0:originalRestFlatMetric 0 0= -1:=rfl
    rw [g0,sub_neg_eq_add] at err
    exact err
  have bound:A/‖q‖≤1/2:=by
    apply (div_le_iff₀ qp).mpr
    dsimp [S] at qLate
    linarith
  have bb:(1/2:ℝ)^2≤ -G z 0 0:=by
    rw [read00]
    nlinarith only [(le_abs_self (B₁ q 0 0+1)).trans (err0.trans bound)]
  have jet:=c30rTod5_the_true_central_affine_time_angle_pays_the_same_graph_its_full_gradient_row_and_a_positive_pressure_floor
    G h x (n x) M a L (1/2) a₀ Lp (by norm_num)
    ((hS.contDiffAt (Oo.mem_nhds xO)).differentiableAt (by simp))
    (GSym z zW) (unit z zW) (lor z zW) low bb ((GR z (WK zW)).2.2.gVal)
    (geom x xO).1 (geom x xO).2.2.2 (geom x xO).2.1 angle
  have same:=c30rTod5_the_same_old_harmonic_height_recovers_its_exact_unscaled_cartesian_slope_at_the_true_logarithmic_wall_center
    v q ε ep vq
  dsimp only at same
  rw [←hh] at same
  refine ⟨?_,?_⟩
  · intro i
    rw [←same.2.1]
    exact jet.1 i
  · rw [←hwrite.2.1]
    exact jet.2

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_bounded_old_uncut_maximal_graph_has_one_native_cartesian_gradient_bound_and_strict_pressure_floor_on_its_entire_harmonic_end
