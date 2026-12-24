import C30RSeatEndsTheOriginalNormalizedGenuineStationaryClockHasInItsActualFourDimensionalWriterTheIdenticalMetricDualAndInverseQuadraticNormOfItsWrittenDifferentialR2
import C30RTod5TheExactDegenerateGaussianClockAndLogDepthHaveTheirOriginalShearedCoframeAndNoExtraAngularDerivativeR2
import C30RTod5TheOriginalDegenerateGaussianTubeHasAnAbsoluteTemporalClockWithoutAnAuxiliaryAngularDensity
import C30RTod5TheOriginalTimelikeClockCovectorChoosesItsFutureSignFromOneActualNullGeneratorR2

namespace EMClassification.Tod4
open Set Filter Function Matrix WedgeEdge C30RSeatEnds
open Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.RestHarmonic Tod3.Recovery Tod3.SpinClifford Tod3.ChartCovariance
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- In the actual original Gaussian room the power clock has its own
positive future cone and its exact differentiated radial coordinate.
Only the old physical metric, its native inverse norm, and one actual
future null orientation are used. The clock and the log depth retain
their physical event readbacks. -/
theorem c30rTod5_the_original_positive_radius_power_clock_has_its_true_smooth_physical_germ_and_exact_future_cone
    (H:ClassificationInput (M:=M) (S:=S)) (Y:SpaceTimeModel→M) (z:SpaceTimeModel)
    (t ℓ:M→ℝ) (a σ:ℝ) (ap:0<a) (σ₂:σ^2=1) (rp:0<axisRead 1 z)
    (reg:PhysicalRegularAt Y z)
    (readT:c30rTod5GaussianRawPowerClock a σ=ᶠ[𝓝 z](t∘Y))
    (readR:c30rTod5GaussianRawLogDepth=ᶠ[𝓝 z](ℓ∘Y))
    (det: IsUnit ((restMassActualNativeSpacetimeTensorPull Y H.g z).det))
    (price:(axisRead 1 z)^2*c30rTod5ActualClockDualSquare (restMassActualNativeSpacetimeTensorPull Y H.g z)
      (c30rTod5GaussianPowerClockCovector a (axisRead 1 z))≤-a)
    (futureRadial:FutureCausal H.g H.timeDirection (Y z)
      (mfderiv STModel STModel Y z (-σ • eAxis 1))) :
    let r:=axisRead 1 z
    let dY:=mfderiv STModel STModel Y z
    let S₀:=c30rTod5GaussianSpatialTemporalColumns a σ r
    let dt : TVec (Y z)→L[ℝ]ℝ := mfderiv STModel RModel t (Y z)
    let dl : TVec (Y z)→L[ℝ]ℝ := mfderiv STModel RModel ℓ (Y z)
    ContMDiffAt STModel RModel ∞ t (Y z) ∧ ContMDiffAt STModel RModel ∞ ℓ (Y z) ∧
      (∀ w,dt (dY (S₀ w))=r⁻¹*w.1) ∧
      (∀ w,dl (dY (S₀ w))= -w.2.1) ∧
      ∀ w,FutureCausal H.g H.timeDirection (Y z) w→0<dt w := by
  intro r dY S₀ dt dl
  let raw := c30rTod5GaussianRawPowerClock a σ
  let rad := c30rTod5GaussianRawLogDepth
  have r0 : r≠0 := rp.ne'
  have rs : ContDiffAt ℝ ∞ (fun y:SpaceTimeModel=>axisRead 1 y) z := (axisRead 1).contDiff.contDiffAt
  have rt : ContDiffAt ℝ ∞ raw z := by
    change ContDiffAt ℝ ∞ (fun y:SpaceTimeModel=>σ*(axisRead 0 y+a*(axisRead 1 y)⁻¹)) z
    have aC : ContDiffAt ℝ ∞ (fun _ : SpaceTimeModel=>a) z := contDiffAt_const
    have σC : ContDiffAt ℝ ∞ (fun _ : SpaceTimeModel=>σ) z := contDiffAt_const
    exact σC.mul ((axisRead 0).contDiff.contDiffAt.add (aC.mul (rs.inv r0)))
  have rl : ContDiffAt ℝ ∞ rad z := by
    change ContDiffAt ℝ ∞ (fun y:SpaceTimeModel=> -Real.log (axisRead 1 y)) z
    exact (rs.log r0).neg
  obtain ⟨T,w,dual,exactValue⟩:=
    the_material_coordinate_expression_of_a_true_physical_clock_gives_its_actual_smooth_spacetime_germ_and_the_identical_squared_norm_of_its_physical_metric_dual
      H Y z t raw rt reg readT det
  obtain ⟨L,_,_,_⟩:=
    the_material_coordinate_expression_of_a_true_physical_clock_gives_its_actual_smooth_spacetime_germ_and_the_identical_squared_norm_of_its_physical_metric_dual
      H Y z ℓ rad rl reg readR det
  have rt' : fderiv ℝ raw z=dt.comp dY := by
    have e:=readT.mfderiv_eq (I:=STModel) (I':=RModel)
    rw [mfderiv_comp z (T.mdifferentiableAt (by simp)) (reg.1.mdifferentiableAt (by simp)),mfderiv_eq_fderiv] at e
    exact e
  have rl' : fderiv ℝ rad z=dl.comp dY := by
    have e:=readR.mfderiv_eq (I:=STModel) (I':=RModel)
    rw [mfderiv_comp z (L.mdifferentiableAt (by simp)) (reg.1.mdifferentiableAt (by simp)),mfderiv_eq_fderiv] at e
    exact e
  obtain ⟨_,_,tr,lr,tip⟩:=c30rTod5_the_actual_gaussian_power_clock_and_log_depth_have_exact_original_derivatives_in_their_shared_scaled_shear a σ σ₂ z rp
  have row : chartPartial raw z=σ • c30rTod5GaussianPowerClockCovector a r := by
    let G : SpaceTimeModel→L[ℝ]ℝ := σ • (axisRead 0+a • ((-((r^2)⁻¹)) • axisRead 1))
    have iv : HasDerivAt Inv.inv (-((r^2)⁻¹)) r := hasDerivAt_inv r0
    have ih : HasFDerivAt (fun y:SpaceTimeModel=>(axisRead 1 y)⁻¹) ((-((r^2)⁻¹)) • axisRead 1) z :=
      iv.comp_hasFDerivAt z (axisRead 1).hasFDerivAt
    have ff : HasFDerivAt raw G z :=
      ((axisRead 0).hasFDerivAt.add (ih.const_smul a)).const_smul σ
    funext i
    have axis (i j:Ix4) : axisRead i (eAxis j)=if i=j then 1 else 0:=by simp [axisRead,eAxis,eq_comm]
    unfold chartPartial
    rw [ff.fderiv]
    fin_cases i <;> simp [G,c30rTod5GaussianPowerClockCovector,axis,div_eq_mul_inv]
  have sq : H.g (Y z) w w = c30rTod5ActualClockDualSquare (restMassActualNativeSpacetimeTensorPull Y H.g z)
      (c30rTod5GaussianPowerClockCovector a r) := by
    rw [exactValue,row,frameTwoEval_smul_left,frameTwoEval_smul_right]
    unfold c30rTod5ActualClockDualSquare
    rw [←mul_assoc,←pow_two,σ₂,one_mul]
  have neg : H.g (Y z) w w<0:=by
    rw [sq]
    exact (neg_of_mul_neg_right (price.trans_lt (neg_lt_zero.mpr ap)) (sq_nonneg r))
  have posTip : 0<dt (dY (-σ • eAxis 1)) := by
    rw [←show fderiv ℝ raw z (-σ • eAxis 1)=dt (dY (-σ • eAxis 1)) from congrArg (fun B:SpaceTimeModel→L[ℝ]ℝ=>B (-σ • eAxis 1)) rt']
    rw [tip]
    exact div_pos ap (sq_pos_of_pos rp)
  refine ⟨T,L,?_,?_,?_⟩
  · intro w
    rw [rt'] at tr
    exact tr w
  · intro w
    rw [rl'] at lr
    exact lr w
  · exact c30rTod5_one_genuine_future_null_column_orients_the_whole_dual_cone_of_its_same_original_timelike_clock
      H (Y z) dt w (dY (-σ • eAxis 1)) dual neg futureRadial posTip

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_original_positive_radius_power_clock_has_its_true_smooth_physical_germ_and_exact_future_cone