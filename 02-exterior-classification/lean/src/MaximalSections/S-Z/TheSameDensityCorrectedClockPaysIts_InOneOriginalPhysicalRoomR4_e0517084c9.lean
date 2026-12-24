import C30RTod5TheDensityCorrectedClockDerivativeReadsTheActualGaussianBasisAndTheSameScaledPhysicalCoframeR3
import C30RTod5TheSamePhysicalEndBlockControlsItsActualRelativeClockApertureDirectlyFromItsSpatialMetricR3
import C30RSeatEndsTheOriginalNormalizedGenuineStationaryClockHasInItsActualFourDimensionalWriterTheIdenticalMetricDualAndInverseQuadraticNormOfItsWrittenDifferentialR2
import C30RTod5TheOriginalTimelikeClockCovectorChoosesItsFutureSignFromOneActualNullGeneratorR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap WedgeEdge C30RSeatEnds
open Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "E" => (ℝ×ℝ)
local notation "N" => C30RTod5GaussianChartModel

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- Both norm prices are for the genuine physical graph clock v+Γ/r
and its own depth log Γ−log r, not for the provisional small constant
power clock. A true radial future null column fixes the time sign. -/
theorem c30rTod5_the_actual_density_clock_feeds_both_relative_matching_estimates_in_its_own_original_spacetime_room
    (H:ClassificationInput (M:=M) (S:=S))(I:SpaceTimeModel≃L[ℝ]N)
    (Y:SpaceTimeModel→M)(z:SpaceTimeModel)(t ℓ:M→ℝ)
    (Γ:E→ℝ)(σ:ℝ)(σ₂:σ^2=1)(W:E)
    (gp:0<Γ (axisRead 2 z,axisRead 3 z))(rp:0<axisRead 1 z)
    (gs:ContDiffAt ℝ ∞ Γ (axisRead 2 z,axisRead 3 z))
    (reg:PhysicalRegularAt Y z)
    (readT:(c30rTod5RawPhysicalDensityTime Γ σ ∘ c30rTod5WriteActualNativeGaussianPhase)=ᶠ[𝓝 z](t∘Y))
    (readR:(c30rTod5RawPhysicalDensityDepth Γ ∘ c30rTod5WriteActualNativeGaussianPhase)=ᶠ[𝓝 z](ℓ∘Y))
    (det:IsUnit ((restMassActualNativeSpacetimeTensorPull Y H.g z).det))
    (rdir:FutureCausal H.g H.timeDirection (Y z) (mfderiv STModel STModel Y z (-σ • eAxis 1)))
    (c K:ℝ)(cp:0<c)(K0:0≤K) :
    let r:=axisRead 1 z
    let a:=(axisRead 2 z,axisRead 3 z)
    let x:=r/Γ a
    let d:=fderiv ℝ Γ a
    let J₀:N→L[ℝ]SpaceTimeModel:=c30rTod5ReadActualNativeGaussianPhase.comp (c30rTod5ActualDensityClockGaussianFrame (Γ a) x σ d W)
    let J:N→L[ℝ]SpaceTimeModel:=(mfderiv STModel STModel Y z).comp J₀
    let B:N→L[ℝ]N→L[ℝ]ℝ:=(H.g (Y z)).bilinearComp J J
    x≤1 →
    c30rTod5ActualClockDualSquare (restMassActualNativeSpacetimeTensorPull Y H.g z)
      (c30rTod5PhysicalDensityClockCovector (Γ a) r (d (1,0)) (d (0,1)))<0 →
    ‖B‖≤K →
    (∀w:ℝ×E,c*‖w‖^2≤B (0,w) (0,w)) →
    ContMDiffAt STModel RModel ∞ t (Y z) ∧ ContMDiffAt STModel RModel ∞ ℓ (Y z) ∧
    (∀v,FutureCausal H.g H.timeDirection (Y z) v→0<actualStationaryRealTangent (mfderiv STModel RModel t (Y z) v)) ∧
    ∃ C:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      let U:=(1+‖I.toContinuousLinearMap‖)*(1+‖I.symm.toContinuousLinearMap‖)
      let P:=fderiv ℝ (actualGraphWriteOwnEndClock (Y z) C t) 0
      let R:=fderiv ℝ (actualGraphWriteOwnEndClock (Y z) C ℓ) 0
      Metric.ball P (((1+3*K/c)⁻¹/U)*‖P‖)⊆H.actualGraphOwnScaledTemporalCone (Y z) C ∧ ‖R‖≤U*‖P‖ := by
  intro r a x d J₀ J B x1 neg KB gap
  let Y':SpaceTimeModel→L[ℝ]SpaceTimeModel:=mfderiv STModel STModel Y z
  let rawT:=c30rTod5RawPhysicalDensityTime Γ σ ∘ c30rTod5WriteActualNativeGaussianPhase
  let rawR:=c30rTod5RawPhysicalDensityDepth Γ ∘ c30rTod5WriteActualNativeGaussianPhase
  let dt:TVec (Y z)→L[ℝ]ℝ:=mfderiv STModel RModel t (Y z)
  let dl:TVec (Y z)→L[ℝ]ℝ:=mfderiv STModel RModel ℓ (Y z)
  obtain ⟨rt,rl,Jb,row,tr,lr⟩:=
    c30rTod5_the_literal_density_clock_and_log_depth_have_the_true_written_four_covectors_and_their_exact_scaled_coframe_readings Γ σ σ₂ z gp rp gs W
  have xx:0<x:=div_pos rp gp
  obtain ⟨T,w,dual,exactValue⟩:=
    the_material_coordinate_expression_of_a_true_physical_clock_gives_its_actual_smooth_spacetime_germ_and_the_identical_squared_norm_of_its_physical_metric_dual
      H Y z t rawT rt reg readT det
  obtain ⟨L,_,_,_⟩:=
    the_material_coordinate_expression_of_a_true_physical_clock_gives_its_actual_smooth_spacetime_germ_and_the_identical_squared_norm_of_its_physical_metric_dual
      H Y z ℓ rawR rl reg readR det
  have rt':fderiv ℝ rawT z=dt.comp Y':=by
    have j:=readT.mfderiv_eq (I:=STModel) (I':=RModel)
    rw [mfderiv_comp z (T.mdifferentiableAt (by simp)) (reg.1.mdifferentiableAt (by simp)),mfderiv_eq_fderiv] at j
    exact j
  have rl':fderiv ℝ rawR z=dl.comp Y':=by
    have j:=readR.mfderiv_eq (I:=STModel) (I':=RModel)
    rw [mfderiv_comp z (L.mdifferentiableAt (by simp)) (reg.1.mdifferentiableAt (by simp)),mfderiv_eq_fderiv] at j
    exact j
  have sq:H.g (Y z) w w =
      c30rTod5ActualClockDualSquare (restMassActualNativeSpacetimeTensorPull Y H.g z)
        (c30rTod5PhysicalDensityClockCovector (Γ a) r (d (1,0)) (d (0,1))) := by
    rw [exactValue,row,frameTwoEval_smul_left,frameTwoEval_smul_right]
    unfold c30rTod5ActualClockDualSquare
    rw [←mul_assoc,←pow_two,σ₂,one_mul]
    rfl
  have tip:0<dt (Y' (-σ • eAxis 1)):=by
    have rr:fderiv ℝ rawT z (eAxis 1)=σ*(-Γ a/r^2):=by
      change chartPartial rawT z 1=_
      rw [row]
      rfl
    rw [←show fderiv ℝ rawT z (-σ • eAxis 1)=dt (Y' (-σ • eAxis 1)) from
      congrArg (fun A:SpaceTimeModel→L[ℝ]ℝ=>A (-σ • eAxis 1)) rt',map_smul,smul_eq_mul,rr]
    have tt:(-σ)*(σ*(-Γ a/r^2))=σ^2*(Γ a/r^2):=by ring
    rw [tt,σ₂,one_mul]
    exact div_pos gp (sq_pos_of_pos rp)
  have future:=c30rTod5_one_genuine_future_null_column_orients_the_whole_dual_cone_of_its_same_original_timelike_clock
    H (Y z) dt w (Y' (-σ • eAxis 1)) dual (sq.trans_lt neg) rdir tip
  let F:N→M:=Y∘(fun v:N=>z+J₀ v)
  have zero:F 0=Y z:=by simp [F]
  have pM:HasMFDerivAt 𝓘(ℝ,N) STModel (fun v:N=>z+J₀ v) 0 J₀:=
    hasMFDerivAt_iff_hasFDerivAt.mpr (J₀.hasFDerivAt.const_add z)
  have fM:HasMFDerivAt 𝓘(ℝ,N) STModel F 0 J:=by
    change HasMFDerivAt 𝓘(ℝ,N) STModel (Y∘(fun v:N=>z+J₀ v)) 0 (Y'.comp J₀)
    have z0:z+J₀ (0:N)=z:=by simp
    have YY:HasMFDerivAt STModel STModel Y (z+J₀ (0:N)) Y':=by
      rw [z0]
      exact (reg.1.mdifferentiableAt (by simp)).hasMFDerivAt
    exact YY.comp 0 pM
  have oldJ:Function.Bijective Y':=⟨reg.2,(LinearMap.injective_iff_surjective (f:=Y'.toLinearMap)).mp reg.2⟩
  have bJ:Function.Bijective J:=oldJ.comp Jb
  have tF:MDifferentiableAt STModel RModel t (F 0):=zero.symm ▸ T.mdifferentiableAt (by simp)
  have lF:MDifferentiableAt STModel RModel ℓ (F 0):=zero.symm ▸ L.mdifferentiableAt (by simp)
  have td:fderiv ℝ (t∘F) 0=x⁻¹ • (ContinuousLinearMap.fst ℝ ℝ (ℝ×E)):=by
    have e:=(tF.hasMFDerivAt.comp 0 fM).mfderiv
    rw [mfderiv_eq_fderiv,zero] at e
    rw [e]
    apply ContinuousLinearMap.ext
    intro v
    change dt (J v)=x⁻¹*v.1
    exact (congrArg (fun A:SpaceTimeModel→L[ℝ]ℝ=>A (J₀ v)) rt').symm.trans (tr v)
  let radial:N→L[ℝ]ℝ:=(ContinuousLinearMap.fst ℝ ℝ E).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×E))
  have rd:fderiv ℝ (ℓ∘F) 0= -radial:=by
    have e:=(lF.hasMFDerivAt.comp 0 fM).mfderiv
    rw [mfderiv_eq_fderiv,zero] at e
    rw [e]
    apply ContinuousLinearMap.ext
    intro v
    change dl (J v)= -v.2.1
    exact (congrArg (fun A:SpaceTimeModel→L[ℝ]ℝ=>A (J₀ v)) rl').symm.trans (lr v)
  have bound:‖fderiv ℝ (ℓ∘F) 0‖≤1*x⁻¹:=by
    rw [rd,norm_neg,one_mul]
    have Op:‖radial‖≤1:=by
      refine radial.opNorm_le_bound zero_le_one (fun v=>?_ )
      rw [one_mul]
      change ‖v.2.1‖≤‖v‖
      exact (le_max_left ‖v.2.1‖ ‖v.2.2‖).trans (le_max_right ‖v.1‖ ‖v.2‖)
    exact Op.trans ((one_le_inv₀ xx).2 x1)
  have forward(v:N)(V:FutureCausal H.g H.timeDirection (F 0) (mfderiv 𝓘(ℝ,N) STModel F 0 v)):0<v.1:=by
    rw [fM.mfderiv,zero] at V
    have e:(dt (J v))=x⁻¹*v.1:=(congrArg (fun A:SpaceTimeModel→L[ℝ]ℝ=>A (J₀ v)) rt').symm.trans (tr v)
    have h:0<x⁻¹*v.1:=e ▸ future _ V
    exact pos_of_mul_pos_right h (inv_nonneg.mpr xx.le)
  obtain ⟨C,_,_,cone,ratio⟩:=
    c30rTod5_the_actual_normalized_physical_end_frame_and_its_spatial_lower_bound_pay_the_clock_and_log_radius_prices
      H I F fM.mdifferentiableAt t ℓ tF lF x⁻¹ c K 1 (inv_pos.mpr xx) cp K0 zero_lt_one B KB gap td bound
      (fM.mfderiv.symm ▸ bJ) (fun u v=>by rw [fM.mfderiv,zero];rfl) forward
  exact ⟨T,L,future,C,by simpa only [zero] using cone,by simpa only [zero,one_mul] using ratio⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_density_clock_feeds_both_relative_matching_estimates_in_its_own_original_spacetime_room
