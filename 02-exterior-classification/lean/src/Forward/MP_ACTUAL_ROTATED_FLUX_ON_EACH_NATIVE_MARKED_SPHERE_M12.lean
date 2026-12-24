import TOD2_FORWARD_MP_ACTUAL_PUBLIC_MATCH_DETERMINES_ROTATED_NATIVE_PAIRS_M10
import TOD2_REALIZATION_MP_ACTUAL_PHYSICAL_TWO_CHARGES_READ_SAME_NATIVE_SPHERE_R12

/-! Signed flux for an arbitrary actual pulled-back dyonic pencil.
The single center and exterior enclosures are evaluated by the
same finite Coulomb integral, with the literal physical normalization. -/
namespace EMClassification.MPCenters
open Set Function Filter MeasureTheory Metric ConverseGlue Tod3.Recovery Tod4
open Tod3.ChartCovariance
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1220000
local notation "E" => SpaceTimeModel
variable {k:ℕ}
variable {M:Type*} [TopologicalSpace M] [ChartedSpace E M]

theorem mp_actual_marked_rotated_flux_reads_the_enclosed_positive_poles
    (P:MPCenters k) (D:Set M) (C:ChartDiffeo D (MPregion P)) (W:MetricField M)
    (a b:ℝ) (read:∀z∈MPregion P,∀u v:E,
      W (C.invFun z) (mfderiv STModel STModel C.invFun z u)
        (mfderiv STModel STModel C.invFun z v)=chartB (P.actualMPMarkedPencil a b) z u v)
    (ι:SpaceModel→M) (c:SpaceModel) (r:ℝ) (R:0<r)
    (away:∀i,r≠‖c-P.mpActualEuclideanCenter i‖)
    (inR:∀θ φ,actualSphereHomotopySpatialInclusion (c+r • angularDirection θ φ)∈MPregion P)
    (marked:∀θ φ,ι (r • angularDirection θ φ)=
      C.invFun (actualSphereHomotopySpatialInclusion (c+r • angularDirection θ φ))) :
    coordinateSphereFlux W ι r=(∑i:Fin k,if ‖c-P.mpActualEuclideanCenter i‖<r then P.mass i else 0)*b := by
  let L:=actualSphereHomotopySpatialInclusion
  let E₀:=P.actualMPExteriorOpen
  let A:Cov2:=fun z=>physicalPointDual (P.actualMPFullNativeMetric z) (P.actualMPFullNativeFaraday z) 1
  let V:=P.mpActualSameEuclideanHarmonicDeviation
  have O:IsOpen (MPregion P):=by rw [mp_actual_published_region_is_same_native_Cartesian_exterior P];exact E₀.isOpen
  have native (z:E) (Z₀:z∈MPregion P):z∈E₀:=by
    change z∈(P.actualMPExteriorOpen:Set E)
    rw [←mp_actual_published_region_is_same_native_Cartesian_exterior P]
    exact Z₀
  have original:=original_same_native_coordinate_sphere_flux_reads_both_actual_angular_columns (MPregion P)
    O C.invFun C.inv_smooth W (P.actualMPMarkedPencil a b) read ι r c inR marked
  have ff (θ φ:ℝ):
      chartB P.actualMPFullNativeFaraday (L (c+r • angularDirection θ φ))
        (L (r • actualAngularThetaColumn θ φ)) (L (r • actualAngularPhiColumn θ φ))=0 :=
    P.mp_actual_same_native_F_has_zero_two_spatial_polar_columns
      ⟨_,native _ (inR θ φ)⟩ _ _
  have star (θ φ:ℝ) :
      chartB A (L (c+r • angularDirection θ φ))
        (L (r • actualAngularThetaColumn θ φ)) (L (r • actualAngularPhiColumn θ φ))=
        -r^2*Real.sin θ*fderiv ℝ V (c+r • angularDirection θ φ) (angularDirection θ φ) := by
    let b:=fun _ :ℝ=>c
    let ρ:=fun _ :ℝ=>r
    let f₀:=actualSphereHomotopyWrittenMap b ρ
    have F₀ := original_actual_angular_homotopy_is_smooth b ρ contDiff_const contDiff_const
    have v := mp_actual_angular_potential_pulled_two_has_original_signed_radial_density V b ρ
      contDiff_const contDiff_const θ φ 0
    have d := original_actual_angular_homotopy_three_true_columns b ρ contDiff_const contDiff_const θ φ 0
    rw [mp_actual_angular_coordinate_pull_two_rows_in_true_columns _ _ F₀,d.1,d.2.1] at v
    have V₀ : A (L (c+r • angularDirection θ φ))=
        actualSpatialPotentialFluxTwo V (L (c+r • angularDirection θ φ)) :=
      P.mp_actual_same_native_positive_dual_is_real_harmonic_gradient_flux ⟨_,native _ (inR θ φ)⟩
    simp only [chartB_eval,V₀]
    exact v
  have density (θ φ:ℝ) : chartB (P.actualMPMarkedPencil a b) (L (c+r • angularDirection θ φ))
      (L (r • actualAngularThetaColumn θ φ)) (L (r • actualAngularPhiColumn θ φ)) =
      b*(-r^2*Real.sin θ*fderiv ℝ V (c+r • angularDirection θ φ) (angularDirection θ φ)):=by
    rw [mp_actual_marked_pencil_read_pair,ff,star,mul_zero,zero_add]
  refine original.trans ((congrArg (fun g:ℝ=>(4*Real.pi)⁻¹*g)
      (intervalIntegral.integral_congr (fun θ _=>intervalIntegral.integral_congr (fun φ _=>density θ φ)))).trans ?_)
  simp_rw [intervalIntegral.integral_const_mul]
  have m:=P.mp_actual_native_polar_flux_finite_sum_exact c r R away
  unfold actualMPNativeAngularPolarFlux at m
  simp_rw [intervalIntegral.integral_const_mul] at m
  change (4*Real.pi)⁻¹*(b*_)=_
  rw [mul_comm b,←mul_assoc]
  exact congrArg (fun y:ℝ=>y*b) m

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_marked_rotated_flux_reads_the_enclosed_positive_poles
