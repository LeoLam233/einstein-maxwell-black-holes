import C30RSeatEndsEveryNativeRayOfTheTrueScaledExtremeComparisonConeHasExactlyTheCausalTimeOrientationOfItsUnperturbedPhysicalClockForBothSignsOfEveryFrozenRadialSlopeR4
import C30RTod5TheFixedDegenerateRatioWindowChoosesItsOwnSmoothComparisonClockWallAtTheSameUniformPhysicalConeApertureR5
import C30RTod5TheActualScaledInstalledRatioChartWithItsUnitJacobianPaysTheInvertibleFourColumnAndTheExactOriginalMetricBilinearGermR4

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap C30RSeatEnds
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceTimeModel

/-- A nonsingular actual Gram in all four written columns makes the
true spacetime differential onto. No auxiliary chart diffeomorphism
is assumed after the actual physical matrix has been computed. -/
theorem c30rTod5_the_true_physical_gram_of_four_derivative_columns_pays_the_surjectivity_of_that_very_linear_map
    (A:V→L[ℝ]V)(g:V→L[ℝ]V→L[ℝ]ℝ)(G:Matrix Ix4 Ix4 ℝ)
    (r:∀i j,G i j=g (A (eAxis i)) (A (eAxis j)))(u:IsUnit G.det):
    Function.Surjective A:=by
  have form(v:V)(i:Ix4):G.mulVec (fun j=>v j) i=g (A (eAxis i)) (A v):=by
    conv_rhs => rw [←sum_smul_eAxis v,map_sum,map_sum]
    simp only [map_smul,smul_eq_mul,Matrix.mulVec,dotProduct,r]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have inj:Function.Injective A:=by
    intro x y xy
    have e:G.mulVec (fun i=>x i)=G.mulVec (fun i=>y i):=by
      funext i
      rw [form,form,xy]
    have eq:=congrArg (fun v:Ix4→ℝ=>G⁻¹.mulVec v) e
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ u,
      Matrix.one_mulVec,Matrix.one_mulVec] at eq
    ext i
    exact congrFun eq i
  exact (LinearMap.injective_iff_surjective (f:=A.toLinearMap)).mp inj

variable {M S:Type*}[TopologicalSpace M][ChartedSpace V M][TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  {H:ClassificationInput (M:=M) (S:=S)}

set_option maxHeartbeats 0 in
/-- Pull back the actual nonconstant wall through the one real
corotating chart. Its true physical future component is the old
clock component by the two-sided aperture, using the slope frozen
at the tested radius, not a derivative of a varying trial slope. -/
theorem c30rTod5_the_true_scaled_degenerate_wall_is_future_temporal_in_the_original_spacetime_at_every_point_of_its_physical_cone
    {Y:Type*}[TopologicalSpace Y][ChartedSpace (ℝ×ℝ) Y]
    (j:ℝ→ℝ×Y→M)(time:M→ℝ)(up:Bool)(Γ:Y→ℝ)(Φ:Y×ℝ→Y)(i:Y)
    (K:Set (ℝ×(ℝ×ℝ)))(η c m:ℝ)(cp:0≤c)(mp:0<m)(positive:∀q∈K,0<q.1)
    (price:TheActualSameNativeExtremeClockHasBothLogarithmicTiltsInsideItsConcaveTimeConeOverThisCompactRadialAndAngularWindow (H:=H)
       j time up Γ Φ i K η c m)
    (ε:ℝ)(ep:ε∈Ioo (0:ℝ) η)(z:V)(hz:(axisRead 1 z,chargedGaussianAngleProjection z)∈K)
    (w:ℝ→ℝ)(wS:DifferentiableAt ℝ w (axisRead 1 z))
    (small:|axisRead 1 z*deriv w (axisRead 1 z)|≤c)(δ:ℝ)(φ:M→ℝ):
    let X:=originalChargedScaledCorotatingEvent j i Γ Φ ε
    MDifferentiableAt STModel STModel X z→
    MDifferentiableAt STModel RModel time (X z)→MDifferentiableAt STModel RModel φ (X z)→
    (∀v:TVec (X z),FutureCausal H.g H.timeDirection (X z) v→
      0<actualStationaryRealTangent (mfderiv STModel RModel time (X z) v))→
    (φ∘X=ᶠ[𝓝 z](fun x=>time (X x)+(δ-w (axisRead 1 x))/ε))→
    ∀v:TVec (X z),FutureCausal H.g H.timeDirection (X z) v→
      0<actualStationaryRealTangent (mfderiv STModel RModel φ (X z) v):=by
  classical
  intro X Xs Ts Ps old germ v vc
  let A:=mfderiv STModel STModel X z
  let G:=restMassActualNativeSpacetimeTensorPull X H.g z
  let sg:ℝ:=if up then 1 else -1
  let T:=fun x:V=>ε*sg*time (X x)
  let radial:=axisRead (1:Ix4)
  let r:=radial z
  let f:=fun u:ℝ=>sg*w u
  let slope:= -r*deriv f r
  have zr:0<r:=positive _ hz
  have unit:IsUnit G.det:=isUnit_iff_ne_zero.mpr ((price ε ep z hz 0 (by simpa using cp)).1).ne
  have onto:Function.Surjective A:=
    c30rTod5_the_true_physical_gram_of_four_derivative_columns_pays_the_surjectivity_of_that_very_linear_map A (H.g (X z)) G (fun _ _=>rfl) unit
  obtain ⟨v',vread⟩:=onto v
  have vn:v≠0:=by
    intro h
    exact (lt_irrefl (0:ℝ)) (by simpa [h] using vc.2)
  have orient:=every_true_causal_direction_in_that_registered_extreme_receiver_sees_exactly_the_same_sign_from_the_small_logarithmic_tilt_as_from_its_actual_unperturbed_scaled_clock
    j time up Γ Φ i K η c m cp mp positive price ε ep z hz v'
    (show A v'≠0 by rw [vread];exact vn) (by change H.g (X z) (A v') (A v')≤0;rw [vread];exact vc.1)
  have tD:DifferentiableAt ℝ (time∘X) z:=
    mdifferentiableAt_iff_differentiableAt.mp (Ts.comp z Xs)
  have TD:HasFDerivAt T ((ε*sg) • fderiv ℝ (time∘X) z) z:=
    show HasFDerivAt ((ε*sg) • (time∘X)) _ z from tD.hasFDerivAt.const_smul (ε*sg)
  have fD:HasDerivAt f (sg*deriv w r) r:=
    (show HasDerivAt w (deriv w r) r from wS.hasDerivAt).const_mul sg
  have abs_sg:|sg|=1:=by cases up <;> simp [sg]
  have priceslope:|slope|≤c:=by
    dsimp only [slope]
    rw [fD.deriv,abs_mul,abs_neg,abs_mul,abs_sg,one_mul,←abs_mul]
    exact small
  have lg:HasFDerivAt (fun q:V=>Real.log (ε*radial q)) ((r⁻¹) • radial) z:=by
    have e:=((radial.hasFDerivAt).const_smul ε).log (show ε*radial z≠0 from (mul_pos ep.1 zr).ne')
    convert e using 1
    ext v
    simp only [ContinuousLinearMap.smul_apply,Pi.smul_apply,smul_eq_mul]
    dsimp only [r]
    field_simp [ep.1.ne',zr.ne'] <;> ring
  let Lg:=fun q:V=>T q+slope*Real.log (ε*radial q)
  have Ld:HasFDerivAt Lg (((ε*sg) • fderiv ℝ (time∘X) z)+(slope/(radial z)) • radial) z:=by
    convert TD.add (lg.const_smul slope) using 1
    rw [smul_smul,div_eq_mul_inv]
  have wall: fderiv ℝ (fun x:V=>T x-f (radial x)+sg*δ) z=fderiv ℝ Lg z:=
    c30rTod5_the_actual_degenerate_ratio_wall_differential_matches_the_temporal_logarithmic_test_with_its_slope_frozen_at_each_true_point
      _ radial T f (sg*δ) z zr TD fD.differentiableAt slope Lg Ld rfl
  have factored:(fun x:V=>ε*sg*φ (X x))=ᶠ[𝓝 z](fun x=>T x-f (radial x)+sg*δ):=by
    filter_upwards [germ] with x h
    change φ (X x)=time (X x)+(δ-w (radial x))/ε at h
    rw [h]
    dsimp only [T,f]
    field_simp [ep.1.ne'] <;> ring
  have tval:fderiv ℝ (time∘X) z v'=actualStationaryRealTangent (mfderiv STModel RModel time (X z) v):=by
    have e:=mfderiv_comp_apply z Ts Xs v'
    rw [mfderiv_eq_fderiv] at e
    rw [←vread]
    exact e
  have pD:DifferentiableAt ℝ (φ∘X) z:=mdifferentiableAt_iff_differentiableAt.mp (Ps.comp z Xs)
  have Pv:fderiv ℝ (φ∘X) z v'=actualStationaryRealTangent (mfderiv STModel RModel φ (X z) v):=by
    have e:=mfderiv_comp_apply z Ps Xs v'
    rw [mfderiv_eq_fderiv] at e
    rw [←vread]
    exact e
  have wt:fderiv ℝ T z v'=(ε*sg)*actualStationaryRealTangent (mfderiv STModel RModel time (X z) v):=by
    rw [TD.fderiv,ContinuousLinearMap.smul_apply,smul_eq_mul,tval]
  have Pd:HasFDerivAt (fun x:V=>ε*sg*φ (X x)) ((ε*sg) • fderiv ℝ (φ∘X) z) z:=
    show HasFDerivAt ((ε*sg) • (φ∘X)) _ z from pD.hasFDerivAt.const_smul (ε*sg)
  have wp:fderiv ℝ Lg z v'=(ε*sg)*actualStationaryRealTangent (mfderiv STModel RModel φ (X z) v):=by
    rw [←wall,←factored.fderiv_eq,Pd.fderiv,ContinuousLinearMap.smul_apply,smul_eq_mul,Pv]
  have clocks:=orient slope priceslope
  change (0<fderiv ℝ T z v'↔0<fderiv ℝ Lg z v') ∧
    (fderiv ℝ T z v'<0↔fderiv ℝ Lg z v'<0) at clocks
  rw [wt,wp] at clocks
  by_cases h:up
  · have hs:sg=1:=if_pos h
    have P:0<ε*sg:=by rw [hs,mul_one];exact ep.1
    exact (mul_pos_iff_of_pos_left P).mp (clocks.1.mp (mul_pos P (old v vc)))
  · have hs:sg= -1:=if_neg h
    have P:ε*sg<0:=by rw [hs,mul_neg_one];exact neg_neg_of_pos ep.1
    have q:=clocks.2.mp (mul_neg_of_neg_of_pos P (old v vc))
    by_contra hn
    exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos P.le (le_of_not_gt hn))) q

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_physical_gram_of_four_derivative_columns_pays_the_surjectivity_of_that_very_linear_map
#print axioms EMClassification.Tod4.c30rTod5_the_true_scaled_degenerate_wall_is_future_temporal_in_the_original_spacetime_at_every_point_of_its_physical_cone
