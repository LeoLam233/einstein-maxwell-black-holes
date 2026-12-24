import C30RTod5TheOriginalExtremeEndInItsActualUnitRatioTravelFrameHasOneUniformFourColumnErrorToItsOwnCylindricalCapR4
import C30RSeatEndsTheActuallyUnscaledDensityWriterReadsItsSameTimeMinusPhysicalRadiusTimesAngularDriftTangentWithoutSubstitutingAnAuxiliaryStationaryVectorR4

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap C30RSeatEnds
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
local notation "PC" => 𝓘(ℝ,Ω)
variable {M C:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace C][ChartedSpace Ω C]

private theorem tod5_nativeExtremePhase_eq_travelPack(p:ℝ×ℝ×Ω):
    originalChargedNativePhaseVector p=c30rTod5CanonicalTravelSlots.symm p:=by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [c30rTod5CanonicalTravelSlots,originalChargedNativePhaseVector,
    chargedGaussianAngleInjection,eAxis] <;> rfl

/-- A positive density margin in the genuine compact angular room
and the full original compensated Gram estimate yield a negative
square of the actual unscaled moving time leg, not a bound on an
inverse slot or on a model tensor. -/
theorem c30rTod5_the_actual_compensated_extreme_room_pays_its_own_true_differential_and_the_actual_unscaled_negative_radius_time_leg
    (g:MetricField M)(j:ℝ→ℝ×C→M)(Γ:C→ℝ)(Φ:C×ℝ→C)
    (i:C)(B:Set Ω)(w:Ω→Ω)(γ:Ω→Ω→L[ℝ]Ω→L[ℝ]ℝ)(η K m:ℝ)
    (ep:0<η)(kp:0<K)(mp:0<m)
    (minΓ:∀θ∈B,m≤Γ ((chartAt Ω i).symm θ))
    (price:∀ε∈Ioo (0:ℝ) η,∀θ∈B,
      let X:=originalChargedScaledCorotatingEvent j i Γ Φ ε
      let z:=c30rTod5CanonicalTravelSlots.symm (0,1,θ)
      let V:=c30rTod5OriginalExtremeCoframeLeg 1 (w θ)
      let G:C30RTod5AnnulusTensor:=fun a b=>chartB (restMassActualNativeSpacetimeTensorPull X g) z (V (eAxis a)) (V (eAxis b))
      dist G (c30rTod5NormalizedOriginalExtremeCapFourMatrix (Γ ((chartAt Ω i).symm θ)) (γ θ))≤K*ε):
    ∃v>0,∀r∈Ioo (0:ℝ) v,∀θ∈B,
      let X:=originalChargedScaledCorotatingEvent j i Γ Φ 1
      let q:=originalChargedNativePhaseVector (0,r,θ)
      let b:=mfderiv NativeSpaceTimeModel STModel X q (originalSharpExtremeTimeMinusDriftTangent r (w θ))
      MDifferentiableAt STModel STModel (originalChargedScaledCorotatingEvent j i Γ Φ r)
        (c30rTod5CanonicalTravelSlots.symm (0,1,θ)) ∧ g (X q) b b<0:=by
  refine ⟨min η (m/(2*K)),lt_min ep (div_pos mp (mul_pos (by norm_num) kp)),?_⟩
  intro r hr θ hθ X q b
  let v₁:=originalSharpExtremeTimeMinusDriftTangent 1 (w θ)
  let X₁:=originalChargedScaledCorotatingEvent j i Γ Φ r
  let z:=originalChargedNativePhaseVector (0,1,θ)
  let V:=c30rTod5OriginalExtremeCoframeLeg 1 (w θ)
  have ve:V (eAxis 0)=v₁:=by
    unfold V v₁ c30rTod5OriginalExtremeCoframeLeg originalSharpExtremeTimeMinusDriftTangent
    rw [tod5_nativeExtremePhase_eq_travelPack]
    congr 1
    simp [eAxis]
  let G:C30RTod5AnnulusTensor:=fun a b=>chartB (restMassActualNativeSpacetimeTensorPull X₁ g) z (V (eAxis a)) (V (eAxis b))
  let A:=c30rTod5NormalizedOriginalExtremeCapFourMatrix (Γ ((chartAt Ω i).symm θ)) (γ θ)
  have estimate:‖G-A‖≤K*r:=by
    rw [←dist_eq_norm]
    simpa only [G,A,V,X₁,z,tod5_nativeExtremePhase_eq_travelPack] using
      price r ⟨hr.1,hr.2.trans_le (min_le_left _ _)⟩ θ hθ
  have entry:=((Matrix.norm_le_iff (mul_nonneg kp.le hr.1.le)).mp estimate) 0 0
  change ‖G 0 0-A 0 0‖≤K*r at entry
  have a00:A 0 0= -Γ ((chartAt Ω i).symm θ):=by simp [A,c30rTod5NormalizedOriginalExtremeCapFourMatrix]
  have rb:K*r<m/2:=by
    have h: r*(2*K)<m:=(lt_div_iff₀ (mul_pos (by norm_num) kp)).mp
      (hr.2.trans_le (min_le_right _ _))
    nlinarith only [h]
  have neg:G 0 0<0:=by
    rw [Real.norm_eq_abs,a00,abs_le] at entry
    linarith only [entry.2,rb,minΓ θ hθ,mp]
  let d:=mfderiv NativeSpaceTimeModel STModel X₁ z v₁
  have physical:g (X₁ z) d d=G 0 0:=by
    change g (X₁ z) d d=chartB (restMassActualNativeSpacetimeTensorPull X₁ g) z (V (eAxis 0)) (V (eAxis 0))
    rw [ve]
    exact (Tod3.Recovery.actual_recovery_original_native_tensor_pull_reads_all_physical_tangent_pairings
      g X₁ z v₁ v₁).symm
  have dneg:g (X₁ z) d d<0:=physical.trans_lt neg
  have sm:MDifferentiableAt NativeSpaceTimeModel STModel X₁ z:=by
    by_contra h
    have dz:d=0:=by
      change mfderiv NativeSpaceTimeModel STModel X₁ z v₁=0
      rw [mfderiv_zero_of_not_mdifferentiableAt h]
      rfl
    simpa only [dz,map_zero,ContinuousLinearMap.zero_apply,lt_irrefl] using dneg
  refine ⟨?_,?_⟩
  · rw [←tod5_nativeExtremePhase_eq_travelPack]
    exact sm
  have h:=the_same_extreme_scaled_event_and_its_full_unscaled_terminal_writer_send_their_respective_time_minus_drift_vectors_to_exactly_the_same_original_physical_tangent_after_the_true_scale
    j Γ Φ i r hr.1 0 1 θ (w θ)
  have point:X₁ z=X q:=by simpa only [X₁,X,z,q,zero_div,mul_one] using h.1
  have scale:(b:E)=r • (d:E):=by
    let z':E:=originalChargedNativePhaseVector (0/r,r*1,θ)
    have e:=h.2 sm
    change (mfderiv NativeSpaceTimeModel STModel X z'
      (originalSharpExtremeTimeMinusDriftTangent (r*1) (w θ)):E)=r • (d:E) at e
    have zq:z'=q:=by simp only [z',q,zero_div,mul_one]
    have ee:=congrArg (fun z':E=>(mfderiv NativeSpaceTimeModel STModel X z'
      (originalSharpExtremeTimeMinusDriftTangent r (w θ)):E)) zq
    rw [mul_one] at e
    exact ee.symm.trans e
  have compare:g (X q) (b:E) (b:E)=g (X₁ z) (r • (d:E)) (r • (d:E)):=
    (congrArg (fun p:M=>g p (b:E) (b:E)) point).symm.trans
      (congrArg (fun x:E=>g (X₁ z) x x) scale)
  rw [compare]
  have eq:g (X₁ z) (r • d) (r • d)=r^2*g (X₁ z) d d:=by
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  rw [eq]
  exact mul_neg_of_pos_of_neg (sq_pos_of_pos hr.1) dneg

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_compensated_extreme_room_pays_its_own_true_differential_and_the_actual_unscaled_negative_radius_time_leg
