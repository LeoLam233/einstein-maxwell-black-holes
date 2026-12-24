import C30RTod5TheSameActualFixedAlphaExtremeReceivingRoomPaysItsTrueInverseTimeAndVerticalTimelikeMarginsBeforeAnyOldHeightEstimate

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.RestHarmonic Tod3.StationaryTransform
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
variable {M C:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
 [TopologicalSpace C][ChartedSpace Ω C][IsManifold I₂ ∞ C]

/-- The native temporal covector is unchanged by the actual fixed-alpha
rewrite. Its physical vertical is exactly the same already-normalized
time-minus-drift vector, so the uniform norm bound in that original
scaled chart needs no return to an artificial scale-one receiver. -/
theorem c30rTod5_the_same_already_scaled_extreme_native_timelike_drift_and_inverse_clock_pay_both_margins_in_its_actual_fixed_alpha_room
    (g:MetricField M)(X:E→M)(a:OpenPartialHomeomorph C Ω)(Φ:C×ℝ→C)
    (V:∀y:C,TangentSpace I₂ y)
    (Fs:ContMDiff (ModelWithCorners.prod I₂ RModel) I₂ ∞ Φ)
    (as:ContMDiffOn I₂ I₂ ∞ a a.source)(bs:ContMDiffOn I₂ I₂ ∞ a.symm a.target)
    (zero:∀y,Φ (y,0)=y)(add:∀y s t,Φ (y,s+t)=Φ (Φ (y,s),t))
    (flow:∀y,IsMIntegralCurve (fun t=>Φ (y,t)) V)
    (z:E)(m l:ℝ)(mp:0<m):
    let Ψ:=c30rTod5OriginalFixedAlphaCoordinateChange a Φ (-1)
    let u:=c30rTod5CanonicalTravelSlots z
    let β:=Φ (a.symm u.2.2,-(u.2.1*u.1))
    let w:Ω:=mfderiv I₂ I₂ a β (V β)
    let p:=Ψ z
    let W:=originalSharpExtremeTimeMinusDriftTangent u.2.1 w
    let Q:=restMassActualNativeSpacetimeTensorPull X g
    let B:=restMassActualNativeSpacetimeTensorPull (X∘Ψ) g
    z∈c30rTod5OriginalFixedAlphaCoordinateRoom a Φ (-1)→
    MDifferentiableAt NativeSpaceTimeModel STModel X p→
    (Q p).det<0→((Q p)⁻¹) 0 0≤ -l→
    g (X p) (mfderiv NativeSpaceTimeModel STModel X p W) (mfderiv NativeSpaceTimeModel STModel X p W)≤ -m→
    (B z).det<0 ∧ l≤graphActualClockSquare B (axisRead 0) z ∧
    B z 0 0≤ -m ∧ chartB B z (eAxis 0) (eAxis 0)<0:=by
  intro Ψ u β w p W Q B hz xD det c tr
  obtain ⟨Uo,_,sm,_,_,_,_⟩:=
    c30rTod5_the_actual_extreme_fixed_alpha_rechart_is_smooth_with_its_true_inverse_and_keeps_the_original_time_and_radius
      a Φ (-1) Fs as bs zero add
  have ΨD:DifferentiableAt ℝ Ψ z:=(sm.contDiffAt (Uo.mem_nhds hz)).differentiableAt (by simp)
  have hasβ:β∈a.source:=by simpa only [β,u,neg_one_mul] using hz.2
  have col:fderiv ℝ Ψ z (eAxis 0)=W:=
    c30rTod5_the_real_fixed_alpha_extreme_time_column_has_exactly_its_original_scaled_corotating_tangent a Φ V as zero add flow z hasβ ΨD
  have fd:HasMFDerivAt NativeSpaceTimeModel NativeSpaceTimeModel Ψ z (fderiv ℝ Ψ z):=
    ΨD.hasFDerivAt.hasMFDerivAt
  have dx:= (xD.hasMFDerivAt.comp z fd).mfderiv
  have vel:mfderiv NativeSpaceTimeModel STModel (X∘Ψ) z (eAxis 0)=
      mfderiv NativeSpaceTimeModel STModel X p W:=by
    rw [dx]
    change mfderiv NativeSpaceTimeModel STModel X p (fderiv ℝ Ψ z (eAxis 0))=_
    rw [col]
  have four:B z 0 0≤ -m:=by
    change g (X p) (mfderiv NativeSpaceTimeModel STModel (X∘Ψ) z (eAxis 0))
      (mfderiv NativeSpaceTimeModel STModel (X∘Ψ) z (eAxis 0))≤_
    rwa [vel]
  obtain ⟨Ju,_,eq,_,inv⟩:=
    c30rTod5_the_original_fixed_alpha_pullback_preserves_its_genuine_native_inverse_time_margin
      g X a Φ (-1) Fs as bs zero add z hz (isUnit_iff_ne_zero.mpr det.ne)
  let D:Matrix Ix4 Ix4 ℝ:=fun i j=>fderiv ℝ Ψ z (eAxis j) i
  have d:(B z).det=(Q p).det*D.det^2:=by
    change B z=D.transpose*(Q p)*D at eq
    rw [eq,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
    ring
  have neg:(B z).det<0:=by
    rw [d]
    exact mul_neg_of_neg_of_pos det (sq_pos_of_ne_zero (isUnit_iff_ne_zero.mp Ju))
  have clock:l≤graphActualClockSquare B (axisRead 0) z:=by
    rw [c30rTod5_the_actual_affine_time_covector_has_exactly_the_negative_inverse_time_slot_of_its_written_physical_metric,inv]
    linarith only [c]
  refine ⟨neg,clock,four,?_⟩
  rw [chartB_axes]
  exact four.trans_lt (neg_lt_zero.mpr mp)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_already_scaled_extreme_native_timelike_drift_and_inverse_clock_pay_both_margins_in_its_actual_fixed_alpha_room
