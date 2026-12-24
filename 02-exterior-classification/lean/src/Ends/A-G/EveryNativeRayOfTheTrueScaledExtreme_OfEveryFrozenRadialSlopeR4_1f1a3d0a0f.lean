import C30RSeatEndsTheUniformTwoSidedScaledLogarithmicClockAperturePreservesTheGenuineOriginalTimeOrientationOnEveryNonzeroPhysicalCausalDirectionR2
namespace EMClassification.Tod4
open C30RSeatEnds
open Set Filter Function Topology
open EMClassification ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod3.StationaryRicci Tod3.StationaryPrimitive Tod3.ChartCovariance Tod4 WedgeEdge
open scoped Topology Manifold ContDiff
open EMClassification.Tod3.SpinObstruction.C30RSeatSpin
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
open scoped Matrix BigOperators
set_option maxHeartbeats 0 in
theorem every_true_causal_direction_in_that_registered_extreme_receiver_sees_exactly_the_same_sign_from_the_small_logarithmic_tilt_as_from_its_actual_unperturbed_scaled_clock
 {H:ClassificationInput (M:=M) (S:=S)} {C:Type*}[TopologicalSpace C][ChartedSpace Y C](j:ℝ→ℝ×C→M)(time:M→ℝ)(up:Bool)
 (Γ:C→ℝ)(Φ:C×ℝ→C)(i:C)(K:Set (ℝ×Y))(η c m:ℝ)(cp:0≤c)(mp:0<m)(positive:∀q∈K,0<q.1)
 (price:TheActualSameNativeExtremeClockHasBothLogarithmicTiltsInsideItsConcaveTimeConeOverThisCompactRadialAndAngularWindow (H:=H) j time up Γ Φ i K η c m):
 ∀ε∈Ioo (0:ℝ) η,∀z:E,(axisRead 1 z,chargedGaussianAngleProjection z)∈K→
 let X:=originalChargedScaledCorotatingEvent j i Γ Φ ε
 let σ:ℝ:=if up then 1 else -1
 let F:=fun q:E=>ε*σ*time (X q)
 let L:=fun q:E=>Real.log (ε*axisRead 1 q)
 ∀v:E,let w:=mfderiv STModel STModel X z v
 w≠0→H.g (X z) w w≤0→∀s:ℝ,|s|≤c→
 (0<fderiv ℝ F z v↔0<fderiv ℝ (fun q=>F q+s*L q) z v) ∧
 (fderiv ℝ F z v<0↔fderiv ℝ (fun q=>F q+s*L q) z v<0):=by
 classical
 intro ε er z hz X σ F L
 let h(s:ℝ):E→ℝ:=fun q=>F q+s*L q
 have Hzero:h 0=F:=by funext q; simp [h]
 have lim(s:ℝ)(hs:|s|≤c):=(price ε er z hz s hs)
 have zs:abs (0:ℝ)≤c:=by simpa using cp
 have detneg:((restMassActualNativeSpacetimeTensorPull X H.g z).det)<0:=(lim 0 zs).1
 have FD:DifferentiableAt ℝ F z:=by
    by_contra imp
    have measure:= (lim 0 zs).2.2 (eAxis 0) (by simp [axisRead,eAxis]) (by simp [axisRead,eAxis])
    change fderiv ℝ (h 0) z (eAxis 0)=1 at measure
    rw [Hzero,fderiv_zero_of_not_differentiableAt imp,ContinuousLinearMap.zero_apply] at measure
    norm_num at measure
 have LD:DifferentiableAt ℝ L z:=by
    exact (((axisRead 1).differentiableAt).const_mul ε).log (mul_pos er.1 (positive _ hz)).ne'
 let a:=fderiv ℝ F z
 let b:=fderiv ℝ L z
 have HD(s:ℝ):fderiv ℝ (h s) z=a+s • b:=(FD.hasFDerivAt.add (LD.hasFDerivAt.const_smul s)).fderiv
 have rows(s:ℝ):chartPartial (h s) z=fun k:Ix4=>a (eAxis k)+s*b (eAxis k):=by
    funext k;change fderiv ℝ (h s) z (eAxis k)=_
    rw [HD];rfl
 have Hprice(s:ℝ)(hs:s∈Icc (-c) c):c30rTod5ActualClockDualSquare (restMassActualNativeSpacetimeTensorPull X H.g z)
      (fun k:Ix4=>a (eAxis k)+s*b (eAxis k))<0:=by
    rw [←rows]
    exact ((lim s (abs_le.mpr hs)).2.1).trans_lt (neg_lt_zero.mpr mp)
 have whole:=the_actual_pulled_back_original_spacetime_metric_preserves_the_time_orientation_of_every_genuine_causal_direction_for_every_tilt_in_the_whole_negative_inverse_clock_aperture
     H X z a b c cp (isUnit_iff_ne_zero.mpr detneg.ne) Hprice
 intro v w wn sign s small
 change (0<a v↔0<fderiv ℝ (h s) z v) ∧ (a v<0↔fderiv ℝ (h s) z v<0)
 rw [HD]
 exact whole v wn sign s (abs_le.mp small)
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.every_true_causal_direction_in_that_registered_extreme_receiver_sees_exactly_the_same_sign_from_the_small_logarithmic_tilt_as_from_its_actual_unperturbed_scaled_clock
