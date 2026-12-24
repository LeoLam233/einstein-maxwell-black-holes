import C30RTod5EachActualSolvedPositiveHarmonicPagePaysOneUniformOriginalFarCenterSlopeAndPressureForItsSameRetainedLogGraphR2
import C30RTod5EveryActualSharpCompactZeroSuppliesItsOriginalStationaryCartesianEquationInItsNormalizedHarmonicBuffer
import C30RTod5TheSameActuallyNormalizedSharpOuterCartesianFieldPaysItsFullMatrixJetAndTrueLorentzRoomBeforeAnyGraphR4
import C30RTod5TheSameCanonicalHarmonicCenterPaysItsExactStationaryCartesianSlopeAndPressureBeforeDilation
import C30RTod5TheTrueNearFlatStationaryInteriorFirstJetConstantIsChosenBeforeAnyOriginalHarmonicHeight
import C30RTod5TheSameActualHarmonicCartesianBufferKeepsEveryMovingCenterAndItsTrueUnscaledGraphDifferentialR2
import C30RTod5TheSameTrueBoundedDerivativeHeightExtendsOnlyToRunItsPhysicalDifferenceQuotientsOnOneBufferedRoom

namespace EMClassification.Tod4
open Set Function Filter Topology TopologicalSpace Metric ContinuousLinearMap C30RSeatEnds
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff Manifold BoundedContinuousFunction BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel

local notation "Mat" => (Ix4→Ix4→ℝ)
set_option maxHeartbeats 0 in
/-- On the same actual retained page and the same true harmonic chart,
the first derivatives of the very same compact positive maximal height
vanish uniformly like the reciprocal comparison radius. All constants
precede the choice of graph and parameter. The actual exact stationary
equation is used only in the genuine time-preserving Cartesian roof. -/
theorem c30rTod5_every_actual_positive_sharp_zero_pays_the_true_uniform_small_physical_harmonic_first_jet_on_its_original_unchanged_outer_page
    {M S:Type*}[TopologicalSpace M][TopologicalSpace S]
    [ChartedSpace E M][ChartedSpace V S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
    {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (unit:N.a=1)(qa:N.electric=Qe.a)(qb:N.magnetic=Qe.b)(qψ:N.twist=Qe.ψ)
    (k:OpenPartialHomeomorph (C30RBase H) V)
    (eAF:OpenPartialHomeomorph (C30RBase H) (ℝ×ActualEndUnitSphere))(B:ℝ)
    (AF:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k eAF B)
    (δ:ℝ)(dp:0<δ)(d1:δ≤1)(B₀:ℝ)(B₀p:0≤B₀):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    ∃R≥1,∃C≥0,
    ∀{T:Type*}[TopologicalSpace T][T2Space T][ChartedSpace V T][IsManifold CutModel ∞ T]
      (A:ActualSpatialMetricAtlas T)(F:C30RTod5ActualSameFillingSharpFamily A)
      (P:OpenPartialHomeomorph (C30RBase H) T)(s:ℝ),s∈Icc δ (1:ℝ)→
    ∀ (u:T→ᵇℝ)(q:V),R<‖q‖→
    let v:=fun y:V=>u (P (k.symm y))
    (∀y∈ball q (3*‖q‖/4),y∈k.target ∧ k.symm y∈P.source ∧ |v y|≤B₀)→
    (∀p∈P.source,∀r∈P.source,r∈(extChartAt CutModel p).source→
       let a:=A.chart (P p)
       let e₀:=extChartAt CutModel p
       P r∈a.source ∧ a (P r)=e₀ r ∧ ∀t:ℝ,
       (F.nativeSharp s).metricAt 0 (P p) (actualAxisRepack.symm (t,e₀ r))=
         c30rGSharpFromOriginal N Qe p s (actualAxisRepack.symm (t,e₀ r)))→
    (∀p,ContDiffOn ℝ ∞ (u∘(A.chart p).symm) (A.chart p).target)→
    (F.nativeSharp s).pressureAdmissible 0 u→actualFillingCompactADMPhysicalResidual A (F.nativeSharp s) 0 u=0→
    (∀p y,y∈(A.chart p).target→∃L:E≃L[ℝ]E,∀v w,
       chartB ((F.nativeSharp s).metricAt 0 p) (actualAxisRepack.symm (0,y)) v w=graphMinkowskiPair (L v) (L w))→
    ∀i:Ix3,|fderiv ℝ v q (endUnitAxis i)|≤C/‖q‖:=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  obtain ⟨R₀,R₀1,p,p0,J,J0,readCenter⟩:=
    c30rTod5_every_true_solved_positive_harmonic_graph_has_one_uniform_center_first_jet_and_strict_pressure_on_its_unmodified_far_buffer
      N Qe unit qa qb qψ k eAF B AF δ dp d1 B₀ B₀p
  let geom(ρ:ℝ)(ρp:0<ρ):=
    c30rTod5_the_true_canonically_normalized_sharp_outer_matrix_has_full_Ctwo_linear_rates_and_its_original_open_lorentz_cartesian_room
      N Qe unit qa qb qψ k eAF B AF δ dp d1 ρ ρp
  obtain ⟨R₁,R₁1,D,D0,metric⟩:=geom 1 zero_lt_one
  let L:=3*J
  let Hb:=128*B₀/δ
  have L0:0≤L:=by dsimp [L];positivity
  have Hb0:0≤Hb:=by dsimp [Hb];positivity
  obtain ⟨ρ,ρp,C,C0,improve⟩:=
    c30rTod5_the_same_uniform_harmonic_jet_constant_can_be_chosen_before_all_actual_stationary_cartesian_graphs
      L L p Hb D L0 L0 p0 Hb0 D0
  obtain ⟨R₂,_,_,_,narrow⟩:=geom ρ ρp
  let R:=max (2*R₀) (max R₁ R₂)
  have R1:1≤R:=R₁1.trans ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨R,R1,C,C0,?_⟩
  intro T _ _ _ _ A F P s ss u q qfar v kept reg uc pz zero ol
  let ε:=‖q‖/128
  let ν:=(2*s)/(1+s)
  let ℓ:=c30rAFSharpLengthUnit s
  let a:=actualGraphOuterDilation q ε
  let X:=fun z:E=>(restMassActualProductChartRead N.product k 1 z).val
  let raw:=fun y:V=>restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s) (restTimeWrittenSlice 0 y)
  let A₀:=fun i=>ℓ*c30rTod5CartesianClockMultiplier ν i
  let B₁:V→Mat:=fun y i j=>A₀ i*A₀ j*raw (a y) i j
  let G:Cov2:=fun z=>B₁ (actualAxisRepack z).2
  let h:=fun y:V=>v (a y)/(ε*ν)
  let v₀:=fun y:V=>v y/ν
  let r:=‖q‖
  let U:=ball (0:V) 16
  let U₄:Opens E:=⟨(fun z:E=>(actualAxisRepack z).2)⁻¹'ball (0:V) 64,
    isOpen_ball.preimage (continuous_snd.comp actualAxisRepack.continuous)⟩
  have rp:0<r:=zero_lt_one.trans (R1.trans_lt qfar)
  have ep:0<ε:=div_pos rp (by norm_num)
  have sp:0<s:=dp.trans_le ss.1
  have νp:0<ν:=div_pos (mul_pos (by norm_num) sp) (by linarith)
  have νδ:δ≤ν:=ss.1.trans (by
    change s≤2*s/(1+s)
    apply (le_div_iff₀ (show 0<1+s by linarith)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left ss.2 sp.le])
  have ν1:ν≤1:=by
    dsimp [ν]; apply (div_le_iff₀ (show 0<1+s by linarith)).mpr
    linarith only [ss.2]
  have ℓp:0<ℓ:=zero_lt_one.trans_le (c30r_real_sharp_length_unit_is_actual_normalizer s sp ss.2).1
  have Rr:2*R₀<r:=(le_max_left _ _).trans_lt qfar
  have dunit(i:Ix4):c30rAFSharpUnit s i=c30rTod5CartesianClockMultiplier ν i:=by
    cases i using Fin.cases
    · rfl
    · simp [c30rAFSharpUnit,c30rTod5CartesianClockMultiplier,Fin.succ_ne_zero]
  have BB(x:V):B₁ x=(fun i j:Ix4=>
      (c30rAFSharpLengthUnit s*c30rAFSharpUnit s i)*(c30rAFSharpLengthUnit s*c30rAFSharpUnit s j)*raw (a x) i j):=by
    funext i j
    dsimp only [B₁,A₀,ℓ]
    rw [dunit i,dunit j]
  have metric1:=metric q (((le_max_left _ _).trans (le_max_right _ _)).trans_lt qfar) s ss
  have metric2:=narrow q (((le_max_right _ _).trans (le_max_right _ _)).trans_lt qfar) s ss
  have dm:
    ContDiffOn ℝ ∞ B₁ (ball (0:V) 64) ∧
    (∀x∈ball (0:V) 64,(show Matrix Ix4 Ix4 ℝ from B₁ x).transpose=B₁ x ∧
      ‖fderiv ℝ B₁ x‖≤D/r) ∧
    (∀x∈ball (0:V) 64,∀y∈ball (0:V) 64,
      ‖B₁ x-B₁ y‖≤(D/r)*‖x-y‖ ∧
      ‖fderiv ℝ B₁ x-fderiv ℝ B₁ y‖≤(D/r)*‖x-y‖) ∧
    (∀x∈ball (0:V) 64,‖B₁ x-(fun i j:Ix4=>originalRestFlatMetric i j)‖≤ρ) ∧
    ∀z∈U₄,(G z).det<0 ∧ chartB G z (eAxis 0) (eAxis 0)<0 ∧
      ∃J:E≃L[ℝ]E,∀v w,chartB G z v w=graphMinkowskiPair (J v) (J w):=by
    have eq:B₁=(fun x=>fun i j:Ix4=>
      (c30rAFSharpLengthUnit s*c30rAFSharpUnit s i)*(c30rAFSharpLengthUnit s*c30rAFSharpUnit s j)*raw (a x) i j):=funext BB
    refine ⟨by simpa only [eq] using metric1.1,?_,by simpa only [eq,r] using metric1.2.2.1,?_,?_⟩
    · intro x xx
      rw [eq]
      exact ⟨(metric1.2.1 x xx).1,(metric1.2.1 x xx).2.2⟩
    · intro x xx
      rw [BB x]
      exact (metric2.2.1 x xx).2.1
    · intro z zz
      have own:=metric1.2.2.2 z zz
      have same:G=(fun z=>fun i j:Ix4=>
        (c30rAFSharpLengthUnit s*c30rAFSharpUnit s i)*(c30rAFSharpLengthUnit s*c30rAFSharpUnit s j)*raw (a (actualAxisRepack z).2) i j):=
        funext (fun x=>BB _)
      simpa only [same] using own
  have sub(x:V)(Xx:x∈U):x∈ball (0:V) 64:=ball_subset_ball (by norm_num) Xx
  have mv(x:V)(xx:x∈U):=c30rTod5_the_same_moving_harmonic_recenter_keeps_the_entire_physical_half_radius_within_its_true_outer_buffer q x rp xx
  have gj:MapsTo (actualGraphTiltedRepackImmersion h) U U₄:=by
    intro x xx
    change (actualAxisRepack (actualAxisRepack.symm (h x,x))).2∈ball (0:V) 64
    rw [actualAxisRepack.apply_symm_apply]
    exact sub x xx
  have gs(i j:Ix4):ContDiffOn ℝ ∞ (fun z=>G z i j) U₄:=
    ((contDiffOn_pi.mp (contDiffOn_pi.mp dm.1 i) j).comp
      (contDiff_snd.comp actualAxisRepack.contDiff).contDiffOn (fun _ Z=>Z))
  obtain ⟨_,_,_,_,_,_,ks,ki,_⟩:=AF
  have actual:=
    c30rTod5_the_actual_native_sharp_zero_supplies_its_same_stationary_maximal_equation_on_the_true_normalized_harmonic_cartesian_buffer
      N Qe A F P k u s q ε ν ℓ ep νp ℓp U isOpen_ball U₄ uc pz zero
      (fun x xx=>⟨(kept _ (mv x xx).2.1).1,(kept _ (mv x xx).2.1).2.1⟩)
      reg ks ki ol gj gs (fun z zz=>(dm.2.2.2.2 z zz).1)
      (fun z zz=>(dm.2.1 _ zz).1) (fun z zz=>(dm.2.2.2.2 z zz).2.2)
      (fun z zz=>(dm.2.2.2.2 z zz).2.1)
  have transfer(x:V)(xx:x∈U):
      fderiv ℝ h x=fderiv ℝ v₀ (a x) ∧
      fderiv ℝ v (a x)=ν • fderiv ℝ h x ∧
      (∀i:Ix3,|fderiv ℝ h x (endUnitAxis i)|≤J) ∧
      p≤c30rTod5OldStationaryMetricPressure (B₁ x,actualGraphSpatialLiftSlope h x):=by
    let q₁:=a x
    let e₁:=‖q₁‖/128
    have m₀:=mv x xx
    have large:R₀<‖q₁‖:=by linarith only [m₀.1,Rr]
    have e₁p:0<e₁:=div_pos (zero_lt_one.trans (R₀1.trans_lt large)) (by norm_num)
    have paid:=readCenter A F P s ss u q₁ large (fun y Y=>kept y (m₀.2.2 Y)) reg uc pz zero ol
    have hl:Real.exp (-18)<1:=by
      simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr (show -(18:ℝ)<0 by norm_num)
    have hr:1<Real.exp 18:=by
      simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr (show (0:ℝ)<18 by norm_num)
    have centerMem:endUnitAxis (0:Ix3)∈c30rTod5HarmonicComparisonOpenSpatialBox:=by
      simp [c30rTod5HarmonicComparisonOpenSpatialBox,endUnitAxis,hl,hr]
    have centerOpen:IsOpen c30rTod5HarmonicComparisonOpenSpatialBox:=
      (c30rTod5_the_true_old_harmonic_log_box_sits_inside_the_actual_cartesian_buffer_and_receives_its_same_small_height_graph
        (fun _:V=>0) (fun _ _=>by norm_num)).2.2.2.2.1
    have log:=c30rTod5_the_exact_canonically_normalized_cartesian_height_has_the_same_three_log_center_slopes_and_true_stationary_pressure
      v raw q₁ e₁ ν ℓ e₁p νp (paid.1.contDiffAt (centerOpen.mem_nhds centerMem))
    have tr:=c30rTod5_the_same_actual_harmonic_height_divided_by_its_true_two_rulers_keeps_the_exact_cartesian_first_jet
      v q x ε ν ep νp (log.1.differentiableAt (by simp))
    refine ⟨tr.1,tr.2,fun i=>?_ ,?_⟩
    · rw [tr.1,log.2.1]
      exact paid.2.2 i
    · have same:actualGraphSpatialLiftSlope h x=actualGraphSpatialLiftSlope v₀ q₁:=by
        unfold actualGraphSpatialLiftSlope
        rw [tr.1]
      rw [same]
      exact paid.2.1.trans_eq log.2.2
  have lgrad(x:V)(xx:x∈U):‖fderiv ℝ h x‖≤L:=
    c30rTod5_the_actual_spatial_basis_rows_bound_the_true_scalar_linear_slot _ J J0 (transfer x xx).2.2.1
  let Lp:NNReal:=⟨L,L0⟩
  obtain ⟨w,wl,we,ws,wd⟩:=
    c30rTod5_the_same_true_height_has_a_global_lipschitz_auxiliary_with_its_identical_smooth_germ_on_the_buffer
      h 0 8 16 (by norm_num) Lp actual.1
      (fun x xx=>lgrad x (closedBall_subset_ball (by norm_num:(8:ℝ)<16) xx))
  let d:=r⁻¹
  have d0:0≤d:=inv_nonneg.mpr rp.le
  have d1:d≤1:=by
    have one:1≤r:=R1.trans qfar.le
    have div:1/r≤1:=(div_le_iff₀ rp).mpr (by simpa only [one_mul] using one)
    simpa only [d,one_div] using div
  have inU(x:V)(xx:x∈ball (0:V) 4):x∈U:=ball_subset_ball (by norm_num) xx
  have in8(x:V)(xx:x∈ball (0:V) 4):x∈ball (0:V) 8:=ball_subset_ball (by norm_num) xx
  have jet(x:V)(xx:x∈ball (0:V) 8):actualGraphSpatialLiftSlope w x=actualGraphSpatialLiftSlope h x:=by
    unfold actualGraphSpatialLiftSlope
    rw [wd x xx]
  have bound:C30RTod5OneTrueCenteredHarmonicJetData L L p Hb D ρ L0 w B₁ d:=by
    refine ⟨⟨d0,d1⟩,wl,ws.mono (ball_subset_ball (by norm_num)),dm.1.mono (ball_subset_ball (by norm_num)),?_,?_,?_⟩
    · intro x xx
      have X:=inU x xx
      have X₆₄:=sub x X
      have bs:=dm.2.1 x X₆₄
      have Hx:|w x|≤Hb*d:=by
        rw [←we (ball_subset_closedBall (in8 x xx))]
        change |v (a x)/(ε*ν)|≤_
        rw [abs_div,abs_of_pos (mul_pos ep νp)]
        calc
          _≤B₀/(ε*ν):=div_le_div_of_nonneg_right (kept _ (mv x X).2.1).2.2 (mul_nonneg ep.le νp.le)
          _≤B₀/(ε*δ):=div_le_div_of_nonneg_left B₀p (mul_pos ep dp) (mul_le_mul_of_nonneg_left νδ ep.le)
          _=Hb*d:=by dsimp only [Hb,d,ε,r];field_simp [rp.ne',dp.ne'] <;> ring
      refine ⟨Hx,bs.1,dm.2.2.2.1 x X₆₄,by simpa only [d,div_eq_mul_inv] using bs.2,?_,?_⟩
      · rw [jet x (in8 x xx)]
        change ‖horizonWrittenDualVector (fderiv ℝ h x)‖≤L
        rw [horizon_written_dual_vector_norm]
        exact lgrad x X
      · rw [jet x (in8 x xx)]
        exact (transfer x X).2.2.2
    · intro x xx y yy
      simpa only [d,div_eq_mul_inv] using dm.2.2.1 x (sub x (inU x xx)) y (sub y (inU y yy))
    · intro x xx
      have law:=(actual.2 x (inU x xx)).2
      have row(i:Ix3):
        graphDir (endUnitAxis i) (fun y=>c30rTod5OldStationaryMetricFlux i (B₁ y,actualGraphSpatialLiftSlope w y)) x=
        graphDir (endUnitAxis i) (fun y=>c30rTod5OldHarmonicCartesianFlux B₁ i (y,actualGraphSpatialLiftSlope h y)) x:=by
        have near:(fun y=>c30rTod5OldStationaryMetricFlux i (B₁ y,actualGraphSpatialLiftSlope w y))=ᶠ[𝓝 x]
            (fun y=>c30rTod5OldHarmonicCartesianFlux B₁ i (y,actualGraphSpatialLiftSlope h y)):=
          (isOpen_ball.eventually_mem (in8 x xx)).mono (fun y yy=>by
            change c30rTod5OldStationaryMetricFlux i (B₁ y,actualGraphSpatialLiftSlope w y)=
              c30rTod5OldHarmonicCartesianFlux B₁ i (y,actualGraphSpatialLiftSlope h y)
            rw [jet y yy]
            exact (c30rTod5_the_real_cartesian_flux_is_an_exact_composition_with_the_same_smooth_metric_slope_map
              B₁ i y (actualGraphSpatialLiftSlope h y)).symm)
        unfold graphDir
        rw [near.fderiv_eq]
      rw [Finset.sum_congr rfl (fun i _=>row i)]
      exact law
  have zero8:(0:V)∈ball (0:V) 8:=mem_ball_self (by norm_num)
  have zeroU:(0:V)∈U:=mem_ball_self (by norm_num)
  have p0read:a 0=q:=by simp [a,actualGraphOuterDilation]
  have ghq:= (transfer 0 zeroU).2.1
  rw [p0read,←wd 0 zero8] at ghq
  intro i
  have sm:|fderiv ℝ w 0 (endUnitAxis i)|≤C*d:=(improve w B₁ d bound).1 i
  rw [ghq,ContinuousLinearMap.smul_apply,smul_eq_mul,abs_mul,abs_of_pos νp]
  calc
    _≤1*|fderiv ℝ w 0 (endUnitAxis i)|:=mul_le_mul_of_nonneg_right ν1 (abs_nonneg _)
    _≤C/r:=by rw [one_mul,div_eq_mul_inv];exact sm

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_every_actual_positive_sharp_zero_pays_the_true_uniform_small_physical_harmonic_first_jet_on_its_original_unchanged_outer_page

