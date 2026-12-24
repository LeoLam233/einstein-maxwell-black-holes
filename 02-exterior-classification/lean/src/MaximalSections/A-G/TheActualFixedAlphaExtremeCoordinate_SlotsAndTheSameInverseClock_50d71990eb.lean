import C30RTod5TheSameFixedTimeRowPreservesTheTrueInverseClockUnderItsMeasuredFourDimensionalCongruence
import C30RTod5TheOriginalExtremeFixedAlphaChangeHasAnActualSmoothLocalInverseAndExactTimeAndRadiusAxesR3
import C30RTod5TheActualOriginalStationarySectionPaysTheSpacelikeMeridianSquareInItsOwnRealRegularFiniteWriterR4

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap C30RSeatEnds
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford Tod3.RestHarmonic
open scoped BigOperators ContDiff Topology Manifold Matrix
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
variable {M C:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
 [TopologicalSpace C][ChartedSpace Ω C][IsManifold I₂ ∞ C]

/-- The true four columns of a bijective native derivative make its
ordinary written Jacobian nondegenerate. -/
private theorem c30rTod5_native_bijective_four_column_matrix_is_nonsingular
    (L:E→L[ℝ]E)(J:Matrix Ix4 Ix4 ℝ)(w:∀i j,J i j=L (eAxis j) i)
    (l:Function.Bijective L): IsUnit J.det:=by
  let I:=LinearEquiv.ofBijective L.toLinearMap l
  let K:Matrix Ix4 Ix4 ℝ:=fun i j=>I.symm (eAxis j) i
  have mul:K*J=1:=by
    ext i j
    have expand (v:E):I.symm v=∑k:Ix4,v k • I.symm (eAxis k):=by
      conv_lhs => rw [←sum_smul_eAxis v]
      simp only [map_sum,map_smul]
    calc
      (K*J) i j=(I.symm (L (eAxis j))) i:=by
        have h:=congrArg (fun v:E=>axisRead i v) (expand (L (eAxis j)))
        simp only [map_sum,map_smul,smul_eq_mul] at h
        change (K*J) i j=axisRead i (I.symm (L (eAxis j)))
        rw [Matrix.mul_apply,h]
        refine Finset.sum_congr rfl (fun k _=>?_ )
        change I.symm (eAxis k) i * J k j = (L (eAxis j)) k * I.symm (eAxis k) i
        rw [w,mul_comm]
      _=(eAxis j) i:=congrArg (fun v:E=>v i) (I.symm_apply_apply (eAxis j))
      _=(1:Matrix Ix4 Ix4 ℝ) i j:=by simp [eAxis,Matrix.one_apply,eq_comm]
  have d:K.det*J.det=1:=by
    simpa only [Matrix.det_mul,Matrix.det_one] using congrArg Matrix.det mul
  refine IsUnit.mk0 _ ?_
  intro hn
  rw [hn,mul_zero] at d
  exact zero_ne_one d

/-- Coordinate congruence for the original physical tensor, applied to
the actual fixed-alpha angular map. Its affine first coordinate is
literally unchanged, hence the native inverse time slot is unchanged. -/
theorem c30rTod5_the_original_fixed_alpha_pullback_preserves_its_genuine_native_inverse_time_margin
    (G:MetricField M)(X:E→M)(a:OpenPartialHomeomorph C Ω)(Φ:C×ℝ→C)(k:ℝ)
    (Fs:ContMDiff (ModelWithCorners.prod I₂ RModel) I₂ ∞ Φ)
    (as:ContMDiffOn I₂ I₂ ∞ a a.source)(bs:ContMDiffOn I₂ I₂ ∞ a.symm a.target)
    (zero:∀y,Φ (y,0)=y)(add:∀y s t,Φ (y,s+t)=Φ (Φ (y,s),t))(z:E):
    let Ψ:=c30rTod5OriginalFixedAlphaCoordinateChange a Φ k
    let Q:=restMassActualNativeSpacetimeTensorPull X G (Ψ z)
    let P:=restMassActualNativeSpacetimeTensorPull (X∘Ψ) G z
    z∈c30rTod5OriginalFixedAlphaCoordinateRoom a Φ k → IsUnit Q.det →
    let J:Matrix Ix4 Ix4 ℝ:=fun i j=>fderiv ℝ Ψ z (eAxis j) i
    IsUnit J.det ∧ (∀ i,J 0 i=stationTime i) ∧ P=J.transpose*Q*J ∧
      IsUnit P.det ∧ (P⁻¹) 0 0=(Q⁻¹) 0 0:=by
  intro Ψ Q P hz Qu J
  obtain ⟨op,_,sm,_,_,axes,inv⟩:=
    c30rTod5_the_actual_extreme_fixed_alpha_rechart_is_smooth_with_its_true_inverse_and_keeps_the_original_time_and_radius
      a Φ k Fs as bs zero add
  have fD:DifferentiableAt ℝ Ψ z:=(sm.contDiffAt (op.mem_nhds hz)).differentiableAt (by simp)
  let L:=fderiv ℝ Ψ z
  have Ju:IsUnit J.det:=c30rTod5_native_bijective_four_column_matrix_is_nonsingular L J (fun _ _=>rfl) (inv z hz)
  have clock:(axisRead 0)∘Ψ=axisRead 0:=funext (fun w=>(axes w).1)
  have clockD:(axisRead 0).comp L=axisRead 0:=by
    have d:=((axisRead 0).hasFDerivAt.comp z fD.hasFDerivAt)
    change HasFDerivAt ((axisRead 0)∘Ψ) ((axisRead 0).comp L) z at d
    rw [clock] at d
    exact d.unique (axisRead 0).hasFDerivAt
  have row(i:Ix4):J 0 i=stationTime i:=by
    have h:=congrArg (fun F:E→L[ℝ]ℝ=>F (eAxis i)) clockD
    change J 0 i=axisRead 0 (eAxis i) at h
    rw [h]
    fin_cases i <;> norm_num [axisRead,eAxis,stationTime]
  have xd:MDifferentiableAt NativeSpaceTimeModel STModel X (Ψ z):=by
    by_contra hn
    have qz:Q=0:=by
      ext i j
      change G (X (Ψ z)) (mfderiv NativeSpaceTimeModel STModel X (Ψ z) (eAxis i))
        (mfderiv NativeSpaceTimeModel STModel X (Ψ z) (eAxis j))=0
      simp only [mfderiv_zero_of_not_mdifferentiableAt hn,ContinuousLinearMap.zero_apply,map_zero]
    rw [qz,Matrix.det_zero] at Qu
    exact not_isUnit_zero Qu
  have DΨ:HasMFDerivAt NativeSpaceTimeModel NativeSpaceTimeModel Ψ z L:=fD.hasFDerivAt.hasMFDerivAt
  have D:HasMFDerivAt NativeSpaceTimeModel STModel (X∘Ψ) z
      ((mfderiv NativeSpaceTimeModel STModel X (Ψ z)).comp L):=xd.hasMFDerivAt.comp z DΨ
  have vals(i j:Ix4):P i j=chartB (restMassActualNativeSpacetimeTensorPull X G) (Ψ z) (L (eAxis i)) (L (eAxis j)):=by
    rw [c30rTod5_the_native_four_tensor_of_the_actual_physical_writer_pairs_every_original_tangent]
    let d:=mfderiv NativeSpaceTimeModel STModel (X∘Ψ) z
    let b:=mfderiv NativeSpaceTimeModel STModel X (Ψ z)
    have vs(k:Ix4):d (eAxis k)=b (L (eAxis k)):=
      congrArg (fun A:E→L[ℝ]E=>A (eAxis k)) D.mfderiv
    change G (X (Ψ z)) (d (eAxis i)) (d (eAxis j))=G (X (Ψ z)) (b (L (eAxis i))) (b (L (eAxis j)))
    exact congrArg₂ (fun u v:E=>G (X (Ψ z)) u v) (vs i) (vs j)
  have eq:P=J.transpose*Q*J:=by
    ext i j
    rw [vals,chartB_eval]
    change (∑k:Ix4,∑l:Ix4,Q k l*(J k i*J l j))=(J.transpose*Q*J) i j
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _=>Finset.sum_congr rfl (fun l _=>?_))
    ring
  have v:IsUnit (J.transpose*Q*J).det ∧ ((J.transpose*Q*J)⁻¹) 0 0=(Q⁻¹) 0 0:=
    c30rTod5_the_same_four_dimensional_congruence_with_fixed_first_row_keeps_the_true_inverse_time_entry Q J Qu Ju row
  rw [←eq] at v
  exact ⟨Ju,row,eq,v⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_original_fixed_alpha_pullback_preserves_its_genuine_native_inverse_time_margin
