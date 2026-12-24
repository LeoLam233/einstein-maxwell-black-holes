import C30RTod5TheSameActuallySolvedOldHarmonicTailHasItsTruePressureClassicalFluxAndMeasuredCoerciveFirstJetBeforeAnyDilationR2
import C30RTod5TheActualOriginalCenteredHarmonicTensorPaysBothItsMatrixAndFirstJetLipschitzRatesAtEveryTrueOldEndCenterR5
import C30RTod5OneGenuineNearFlatStationaryHarmonicFamilyGetsBothSmallCenterJetRatesOfTheSameMaximalHeightR5
import C30RTod5TheSameTrueBoundedDerivativeHeightExtendsOnlyToRunItsPhysicalDifferenceQuotientsOnOneBufferedRoom
import C30RTod5TheSamePhysicalAffineCenterReturnsBothMeasuredJetsToTheOriginalUnscaledCartesianHeight

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric C30RSeatEnds
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.SpinClifford Tod3.ChartCovariance
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Mat" => (Ix4→Ix4→ℝ)
variable {M S:Type*}[TopologicalSpace M][TopologicalSpace S][ChartedSpace E M][ChartedSpace V S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

/-- The same uncut original old maximal surface, in the same physical
harmonic ADM chart, pays both original end derivatives. The first
and second scale prices are not part of the hypotheses. The auxiliary
global Lipschitz extension is discarded before the result is returned. -/
theorem c30rTod5_the_same_actual_old_maximal_section_owns_its_first_two_native_ADM_decay_jets_on_the_whole_true_harmonic_end
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (k:OpenPartialHomeomorph Q V)(r:ℝ)(eAF:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))
    (AF:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k eAF r)
    (T:M→ℝ)(Tread:∀p:H.actualOutsideOpen,N.product.symm p=(T p.val,H.actualOrbitProjection p))
    (u:Q→ℝ)(r₀ A:ℝ)(A0:0≤A)
    (height:∀y∈k.target,r₀<‖y‖→|u (k.symm y)|≤A):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let v:=fun y:V=>N.a*u (k.symm y)
    ContMDiff CutModel RModel ∞ u →
    (∀q:Q,c30rTod5CofinalNativeMaximalAt N Qe 1 q (c30rNativeHeight H u q)) →
    ∃R≥1,∃C≥0,∀q:V,R<‖q‖→
      (∀i:Ix3,|graphDir (endUnitAxis i) v q|≤C/‖q‖) ∧
      ∀i j:Ix3,|graphCoreHessian v q i j|≤C/‖q‖^2:=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro v us law
  let B:V→Mat:=fun y=>N.A.toPhysicalChart.metric (restTimeWrittenSlice τ y)
  obtain ⟨R₀,R₀p,P,P0,J,J0,Oo,vS,fS,old⟩:=
    c30rTod5_the_same_actual_uncut_old_section_pays_its_whole_classical_harmonic_tail_with_pressure_and_norm_bounds_before_centering
      N Qe k r eAF AF T Tread u r₀ A A0 height us law
  let O:=restActualExteriorOpen R₀
  obtain ⟨Rg,Rgp,D,D0,geom⟩:=
    c30rTod5_the_old_ADM_harmonic_tensor_on_each_actual_centered_buffer_controls_its_full_native_matrix_and_first_derivative_by_the_same_linear_tail_price N
  let L:=3*J
  let H₀:=128*(N.a*A)
  have L0:0≤L:=by dsimp [L];positivity
  have H0:0≤H₀:=mul_nonneg (by norm_num) (mul_nonneg N.a0.le A0)
  obtain ⟨ρ,ρ0,solve⟩:=
    c30rTod5_the_same_genuine_stationary_harmonic_family_gets_its_true_small_centered_first_two_maximal_height_jets
      L L P H₀ D L0 L0 P0 H0 D0
  let R:=1+Rg+2*R₀+D/ρ
  have Dρ:0≤D/ρ:=div_nonneg D0 ρ0.le
  have R1:1≤R:=by dsimp [R];linarith only [Rgp,R₀p,Dρ]
  have RgR:Rg≤R:=by dsimp [R];linarith only [R₀p,Dρ]
  have rR:2*R₀≤R:=by dsimp [R];linarith only [Rgp,Dρ]
  have DρR:D/ρ≤R:=by dsimp [R];linarith only [Rgp,R₀p]
  let I:Type:={q:V//R<‖q‖}
  let e:=fun a:I=>‖a.val‖/128
  let d:=fun a:I=>‖a.val‖⁻¹
  let fling:=fun (a:I) (x:V)=>actualGraphOuterDilation a.val (e a) x
  let h:=fun (a:I) (x:V)=>(e a)⁻¹ *v (fling a x)
  let G: I→V→Mat:=fun a x=>B (fling a x)
  let W:=ball (0:V) 64
  have rp(a:I):0<‖a.val‖:=zero_lt_one.trans_le (R1.trans a.prop.le)
  have ep(a:I):0<e a:=div_pos (rp a) (by norm_num)
  have dlim(a:I):0≤d a ∧ d a≤1:=by
    refine ⟨inv_nonneg.mpr (rp a).le,?_⟩
    unfold d
    rw [←one_div]
    exact (div_le_iff₀ (rp a)).mpr (by rw [one_mul];exact R1.trans a.prop.le)
  have mt(a:I):ContDiffOn ℝ ∞ (G a) W ∧
      (∀x∈W,‖a.val‖/2<‖fling a x‖ ∧ Matrix.transpose (G a x)=G a x ∧
        ‖G a x-(fun i j:Ix4=>originalRestFlatMetric i j)‖≤D/‖a.val‖ ∧
        ‖fderiv ℝ (G a) x‖≤D/‖a.val‖) ∧
      ∀x∈W,∀y∈W,‖G a x-G a y‖≤(D/‖a.val‖)*‖x-y‖ ∧
        ‖fderiv ℝ (G a) x-fderiv ℝ (G a) y‖≤(D/‖a.val‖)*‖x-y‖:=by
    exact geom a.val (RgR.trans_lt a.prop)
  have maps(a:I):MapsTo (fling a) W O:=by
    intro x X
    change R₀<‖fling a x‖
    have xr:‖a.val‖/2<‖fling a x‖:=((mt a).2.1 x X).1
    have rr:=rR.trans_lt a.prop
    linarith only [xr,rr]
  have fD(y:V)(Y:y∈O)(i:Ix3):DifferentiableAt ℝ
      (fun x=>c30rTod5OldHarmonicCartesianFlux B i (x,actualGraphSpatialLiftSlope v x)) y:=
    ((fS i).contDiffAt (Oo.mem_nhds Y)).differentiableAt (by simp)
  have eq (y:V)(Y:y∈O):(∑i:Ix3,graphDir (endUnitAxis i)
      (fun x=>c30rTod5OldHarmonicCartesianFlux B i (x,actualGraphSpatialLiftSlope v x)) y)=0:=
    (old y Y).2.2.2.2
  have scale(a:I):=c30rTod5_the_same_cartesian_old_stationary_flux_and_the_genuine_affine_annular_height_keep_their_actual_differential_and_equation
    B v a.val (e a) (ep a) O W Oo isOpen_ball (maps a) vS fD eq
  let Lp:NNReal:=⟨L,L0⟩
  have ext(a:I):=c30rTod5_the_same_true_height_has_a_global_lipschitz_auxiliary_with_its_identical_smooth_germ_on_the_buffer
    (h a) 0 8 64 (by norm_num) Lp (scale a).1 (fun x X=>by
      have inW:x∈W:=closedBall_subset_ball (by norm_num:(8:ℝ)<64) X
      have sc:fderiv ℝ (h a) x=fderiv ℝ v (fling a x):=((scale a).2 x inW).1
      rw [sc]
      exact (old (fling a x) (maps a inW)).2.1)
  choose w wl we ws wd using ext
  have pwr (a:I)(x:V)(X:x∈ball (0:V) 8):
      actualGraphSpatialLiftSlope (w a) x=actualGraphSpatialLiftSlope (v) (fling a x):=by
    unfold actualGraphSpatialLiftSlope
    rw [wd a x X,((scale a).2 x (ball_subset_ball (by norm_num:(8:ℝ)≤64) X)).1]
  have inner (x:V)(X:x∈ball (0:V) 4):x∈ball (0:V) 8∧x∈W:=
    ⟨ball_subset_ball (by norm_num) X,ball_subset_ball (by norm_num) X⟩
  have pde (a:I)(x:V)(X:x∈ball (0:V) 4):
    (∑i:Ix3,graphDir (endUnitAxis i)
      (fun y=>c30rTod5OldStationaryMetricFlux i (G a y,actualGraphSpatialLiftSlope (w a) y)) x)=0:=by
    have law:=((scale a).2 x (inner x X).2).2
    have row (i:Ix3):
      graphDir (endUnitAxis i)
        (fun y=>c30rTod5OldStationaryMetricFlux i (G a y,actualGraphSpatialLiftSlope (w a) y)) x=
      graphDir (endUnitAxis i)
        (fun y=>c30rTod5OldHarmonicCartesianFlux (B∘fling a) i (y,actualGraphSpatialLiftSlope (h a) y)) x:=by
      have germ:(fun y=>c30rTod5OldStationaryMetricFlux i (G a y,actualGraphSpatialLiftSlope (w a) y))=ᶠ[𝓝 x]
          (fun y=>c30rTod5OldHarmonicCartesianFlux (B∘fling a) i (y,actualGraphSpatialLiftSlope (h a) y)):=
        (isOpen_ball.eventually_mem (inner x X).1).mono (fun y Y=>by
          have hq:actualGraphSpatialLiftSlope (w a) y=actualGraphSpatialLiftSlope (h a) y:=by
            unfold actualGraphSpatialLiftSlope
            rw [wd a y Y]
          calc
            _=c30rTod5OldStationaryMetricFlux i (B (fling a y),actualGraphSpatialLiftSlope (h a) y):=
              congrArg (fun p:V=>c30rTod5OldStationaryMetricFlux i (B (fling a y),p)) hq
            _=_:=(c30rTod5_the_real_cartesian_flux_is_an_exact_composition_with_the_same_smooth_metric_slope_map
              (B∘fling a) i y (actualGraphSpatialLiftSlope (h a) y)).symm)
      unfold graphDir
      rw [germ.fderiv_eq]
    simpa only [row] using law
  have room (a:I)(x:V)(X:x∈ball (0:V) 4):
      |w a x|≤H₀*d a ∧ Matrix.transpose (G a x)=G a x ∧
      ‖G a x-(fun i j:Ix4=>originalRestFlatMetric i j)‖≤ρ ∧ ‖fderiv ℝ (G a) x‖≤D*d a ∧
      ‖actualGraphSpatialLiftSlope (w a) x‖≤L ∧
      P≤c30rTod5OldStationaryMetricPressure (G a x,actualGraphSpatialLiftSlope (w a) x):=by
    obtain ⟨X₀,X₁⟩:=inner x X
    have price:=(mt a).2.1 x X₁
    have phys:=old (fling a x) (maps a X₁)
    have eH:(e a)⁻¹*(N.a*A)=H₀*d a:=by
      dsimp [e,d,H₀];field_simp [(rp a).ne'] <;> ring
    have hprice:|w a x|≤H₀*d a:=by
      rw [←we a (ball_subset_closedBall X₀)]
      change |(e a)⁻¹*v (fling a x)|≤_
      rw [abs_mul,abs_of_pos (inv_pos.mpr (ep a)),←eH]
      exact mul_le_mul_of_nonneg_left phys.1 (inv_nonneg.mpr (ep a).le)
    have close:D/‖a.val‖≤ρ:=by
      apply (div_le_iff₀ (rp a)).mpr
      have z: D≤‖a.val‖*ρ:=(div_le_iff₀ ρ0).mp (DρR.trans a.prop.le)
      linarith only [z]
    refine ⟨hprice,price.2.1,price.2.2.1.trans close,?_,?_,?_⟩
    · rw [show D*d a=D/‖a.val‖ from (div_eq_mul_inv _ _).symm]
      exact price.2.2.2
    · rw [pwr a x X₀]
      exact phys.2.2.1
    · rw [pwr a x X₀]
      exact phys.2.2.2.1
  obtain ⟨C,C0,better⟩:=solve w G d dlim wl
    (fun a=>(ws a).mono (ball_subset_ball (by norm_num))) (fun a=>(mt a).1.mono (ball_subset_ball (by norm_num)))
    room
    (fun a x X y Y=>by
      rw [show D*d a=D/‖a.val‖ from (div_eq_mul_inv _ _).symm]
      exact (mt a).2.2 x (inner x X).2 y (inner y Y).2)
    pde
  refine ⟨R,R1,128*C,by positivity,fun q Qq=>?_⟩
  let a:I:=⟨q,Qq⟩
  have a0:(0:V)∈ball (0:V) 8:=mem_ball_self (by norm_num)
  have w₁(i:Ix3):graphDir (endUnitAxis i) (w a) 0=graphDir (endUnitAxis i) (h a) 0:=by
    unfold graphDir
    rw [wd a 0 a0]
  have w₂(i j:Ix3):graphCoreHessian (w a) 0 i j=graphCoreHessian (h a) 0 i j:=by
    have eq (k:Ix3):graphDir (endUnitAxis k) (w a)=ᶠ[𝓝 (0:V)] graphDir (endUnitAxis k) (h a):=
      (isOpen_ball.eventually_mem a0).mono (fun x X=>by unfold graphDir;rw [wd a x X])
    change fderiv ℝ (graphDir (endUnitAxis j) (w a)) 0 (endUnitAxis i)=
      fderiv ℝ (graphDir (endUnitAxis j) (h a)) 0 (endUnitAxis i)
    rw [(eq j).fderiv_eq]
  exact c30rTod5_the_same_affine_harmonic_center_returns_the_true_first_and_second_derivative_prices_to_its_original_cartesian_height
    v q ‖q‖ C (rp a) C0 O W Oo isOpen_ball (mem_ball_self (by norm_num)) (maps a) vS
    (fun i=>by rw [←w₁ i];exact (better a).1 i)
    (fun i j=>by rw [←w₂ i j];exact (better a).2 i j)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_actual_old_maximal_section_owns_its_first_two_native_ADM_decay_jets_on_the_whole_true_harmonic_end
