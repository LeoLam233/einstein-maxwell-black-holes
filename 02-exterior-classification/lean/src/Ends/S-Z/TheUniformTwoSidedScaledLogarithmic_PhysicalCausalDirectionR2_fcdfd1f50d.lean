import C30RSeatEndsAFiniteFamilyOfGenuineAngularReceiversMakesOneScaledClockApertureOnTheWholeOriginalExtremeAngleAtEveryPositiveRatioInAFixedBuffer
import C30RSeatEndsTheOriginalNormalizedGenuineStationaryClockHasInItsActualFourDimensionalWriterTheIdenticalMetricDualAndInverseQuadraticNormOfItsWrittenDifferentialR2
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
open EMClassification.Tod3.Recovery EMClassification.Tod3.SpinClifford
open scoped Matrix BigOperators
set_option maxHeartbeats 0 in
theorem the_actual_pulled_back_original_spacetime_metric_preserves_the_time_orientation_of_every_genuine_causal_direction_for_every_tilt_in_the_whole_negative_inverse_clock_aperture
 (H:ClassificationInput (M:=M) (S:=S))(X:E→M)(z:E)(p d:E→L[ℝ]ℝ)(c:ℝ)(cp:0≤c)
 (ug:IsUnit ((restMassActualNativeSpacetimeTensorPull X H.g z).det))
 (price:∀a∈Icc (-c) c,c30rTod5ActualClockDualSquare (restMassActualNativeSpacetimeTensorPull X H.g z)
   (fun i:Ix4=>p (eAxis i)+a*d (eAxis i))<0):
 ∀v:E,let w:=mfderiv STModel STModel X z v
 w≠0→H.g (X z) w w≤0→∀a∈Icc (-c) c,
 (0<p v↔0<p v+a*d v) ∧ (p v<0↔p v+a*d v<0):=by
 classical
 let J:E→L[ℝ]TVec (X z):=mfderiv STModel STModel X z
 let G:=restMassActualNativeSpacetimeTensorPull X H.g
 let row (s:ℝ):Ix4→ℝ:=fun i=>p (eAxis i)+s*d (eAxis i)
 have symmG:(G z).transpose=G z:=by
   ext i k
   exact actualMetric_symmetry H.g H.lorentz (X z) (J (eAxis k)) (J (eAxis i))
 have gram (u v:E):H.g (X z) (J u) (J v)=frameTwoEval (G z) u.ofLp v.ofLp:=by
   let GG:ChartBilinear:=H.g (X z)
   let JJ:E→L[ℝ]E:=J
   let B:ChartBilinear:=GG.bilinearComp JJ JJ
   have eq:=norm_chartB_eq_bilinear_from_same_axes G z u v B (fun _ _=>rfl)
   exact eq.symm.trans (kn_actual_original_frame_matrix_on_real_coordinate_vectors_equals_the_continuous_tensor_on_the_same_vectors G z u.ofLp v.ofLp).symm
 have eval (s:ℝ)(v:E):row s ⬝ᵥ v.ofLp=p v+s*d v:=by
   let A:E→L[ℝ]ℝ:=p+s • d
   change _=A v
   conv_rhs => rw [←sum_smul_eAxis v]
   change ∑i:Ix4,row s i*v i=A (∑i:Ix4,v i • eAxis i)
   simp only [map_sum,map_smul,smul_eq_mul]
   exact Finset.sum_congr rfl (fun i _=>mul_comm _ _)
 intro v w n h a ha
 let k:=fun t:ℝ=>p v+t*d v
 have nz(s:ℝ)(hs:s∈Icc (-c) c):k s≠0:=by
   intro zero
   let U:E:=WithLp.toLp 2 ((G z)⁻¹ *ᵥ row s)
   have raises (v':E):frameTwoEval (G z) U.ofLp v'.ofLp=row s ⬝ᵥ v'.ofLp:=by
     change ((G z)⁻¹ *ᵥ row s) ⬝ᵥ ((G z) *ᵥ v'.ofLp)=_
     rw [Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose,symmG,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ ug,Matrix.one_mulVec]
   have neg:H.g (X z) (J U) (J U)<0:=by
      rw [gram,raises]
      exact price s hs
   have pair:H.g (X z) w (J U)=0:=
     (actualMetric_symmetry H.g H.lorentz (X z) w (J U)).trans
       ((gram U v).trans ((raises v).trans ((eval s v).trans zero)))
   exact (not_lt_of_ge (actualLorentz_causalPerp_nonnegative H.g H.lorentz (X z) w (J U) n h pair)) neg
 have hz:(0:ℝ)∈Icc (-c) c:=⟨neg_nonpos.mpr cp,cp⟩
 have kc:ContinuousOn k (Icc (-c) c):=by dsimp [k];fun_prop
 have iz:=mem_image_of_mem k hz
 have ia:=mem_image_of_mem k ha
 have noCross {u t:ℝ}(hu:u∈k '' Icc (-c) c)(ht:t∈k '' Icc (-c) c)(lo:u≤0)(hi:0≤t):False:=by
    obtain ⟨q,hq,eq⟩:=(isPreconnected_Icc.image k kc).Icc_subset hu ht ⟨lo,hi⟩
    exact (nz _ hq) eq
 have k0:k 0=p v:=by simp [k]
 change (0<p v↔0<k a) ∧ (p v<0↔k a<0)
 rw [←k0]
 exact ⟨⟨fun H=>lt_of_not_ge (fun B=>noCross ia iz B H.le),fun H=>lt_of_not_ge (fun B=>noCross iz ia B H.le)⟩,
       ⟨fun H=>lt_of_not_ge (fun B=>noCross iz ia H.le B),fun H=>lt_of_not_ge (fun B=>noCross ia iz H.le B)⟩⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.the_actual_pulled_back_original_spacetime_metric_preserves_the_time_orientation_of_every_genuine_causal_direction_for_every_tilt_in_the_whole_negative_inverse_clock_aperture
