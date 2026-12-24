import TOD2_REALIZATION_MP_ACTUAL_NATIVE_ANGULAR_SPHERES_KEEP_ALL_LABELS_R11
import TOD2_REALIZATION_MP_ACTUAL_SAME_CARTESIAN_GRADIENT_DUAL_AND_MAGNETIC_ZERO_R9
import TOD2_REALIZATION_MP_ACTUAL_POLAR_FINITE_OTHER_POLES_CANCEL_R12

/-! The target flux on any same marked actual MP time slice
reads the genuine electric dual and vanishing magnetic flux
with the very same native sphere and Hodge orientation. -/
namespace EMClassification.MPCenters
open Set Function Filter MeasureTheory Metric ConverseGlue Tod3.Recovery Tod4
open Tod3.ChartCovariance
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2250000
local notation "E" => SpaceTimeModel
variable {k:ℕ}
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

theorem mp_actual_target_same_two_charge_values_on_a_genuinely_marked_sphere
    (P:MPCenters k) (H:ClassificationInput (M:=M) (S:=S))
    (f:P.actualMPExteriorOpen→M) (J:P.actualMPExteriorOpen→E≃L[ℝ]E)
    (F:∀x u v,H.F (f x) (J x u) (J x v)=P.actualMPManifoldExteriorFaraday x u v)
    (B:MetricField M)
    (B₀:∀x:P.actualMPExteriorOpen,∀u v:E,
      B (f x) (J x u) (J x v)=chartB (fun z=>physicalPointDual (P.actualMPFullNativeMetric z)
        (P.actualMPFullNativeFaraday z) 1) x.val u v)
    (C:ChartDiffeo H.outside (MPregion P))
    (Z:∀x:P.actualMPExteriorOpen,C.invFun x.val=f x)
    (D:∀x:P.actualMPExteriorOpen,∀u:E,(mfderiv STModel STModel C.invFun x.val u:E)=J x u)
    (ι:SpaceModel→M) (c:SpaceModel) (r:ℝ) (R:0<r)
    (away:∀i,r≠‖c-P.mpActualEuclideanCenter i‖)
    (inR:∀θ φ,actualSphereHomotopySpatialInclusion (c+r • angularDirection θ φ)∈MPregion P)
    (marked:∀θ φ,ι (r • angularDirection θ φ)=
      C.invFun (actualSphereHomotopySpatialInclusion (c+r • angularDirection θ φ))) :
    coordinateSphereFlux B ι r=(∑i:Fin k,if ‖c-P.mpActualEuclideanCenter i‖<r then P.mass i else 0)∧
      coordinateSphereFlux H.F ι r=0 := by
  let L:=actualSphereHomotopySpatialInclusion
  let E₀:=P.actualMPExteriorOpen
  let A:Cov2:=fun z=>physicalPointDual (P.actualMPFullNativeMetric z) (P.actualMPFullNativeFaraday z) 1
  let V:=P.mpActualSameEuclideanHarmonicDeviation
  have O : IsOpen (MPregion P):=by
    rw [mp_actual_published_region_is_same_native_Cartesian_exterior P]
    exact E₀.isOpen
  have native (z:E) (Z₀:z∈MPregion P):z∈E₀:=by
    change z∈(P.actualMPExteriorOpen:Set E)
    rw [←mp_actual_published_region_is_same_native_Cartesian_exterior P]
    exact Z₀
  have Fc (z:E) (Z₀:z∈MPregion P) (u v:E):
      H.F (C.invFun z) (mfderiv STModel STModel C.invFun z u) (mfderiv STModel STModel C.invFun z v)=
        chartB P.actualMPFullNativeFaraday z u v:=by
    let x:E₀:=⟨z,native z Z₀⟩
    have W:C.invFun z=f x:=Z x
    have Q:(mfderiv STModel STModel C.invFun z:E→L[ℝ]E)=(J x).toContinuousLinearMap:=
      ContinuousLinearMap.ext (fun u=>D x u)
    change H.F (C.invFun z) ((mfderiv STModel STModel C.invFun z:E→L[ℝ]E) u)
      ((mfderiv STModel STModel C.invFun z:E→L[ℝ]E) v)=_
    rw [W,Q]
    exact F x u v
  have Bc (z:E) (Z₀:z∈MPregion P) (u v:E):
      B (C.invFun z) (mfderiv STModel STModel C.invFun z u) (mfderiv STModel STModel C.invFun z v)=
        chartB A z u v:=by
    let x:E₀:=⟨z,native z Z₀⟩
    have W:C.invFun z=f x:=Z x
    have Q:(mfderiv STModel STModel C.invFun z:E→L[ℝ]E)=(J x).toContinuousLinearMap:=
      ContinuousLinearMap.ext (fun u=>D x u)
    change B (C.invFun z) ((mfderiv STModel STModel C.invFun z:E→L[ℝ]E) u)
      ((mfderiv STModel STModel C.invFun z:E→L[ℝ]E) v)=_
    rw [W,Q]
    exact B₀ x u v
  have Hf := original_same_native_coordinate_sphere_flux_reads_both_actual_angular_columns (MPregion P)
    O C.invFun C.inv_smooth H.F P.actualMPFullNativeFaraday Fc ι r c inR marked
  have Hb := original_same_native_coordinate_sphere_flux_reads_both_actual_angular_columns (MPregion P)
    O C.invFun C.inv_smooth B A Bc ι r c inR marked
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
  constructor
  · refine Hb.trans ((congrArg (fun a:ℝ=>(4*Real.pi)⁻¹*a)
        (intervalIntegral.integral_congr (fun θ _=>intervalIntegral.integral_congr (fun φ _=>star θ φ)))).trans ?_)
    exact P.mp_actual_native_polar_flux_finite_sum_exact c r R away
  · refine Hf.trans ((congrArg (fun a:ℝ=>(4*Real.pi)⁻¹*a)
        (intervalIntegral.integral_congr (fun θ _=>intervalIntegral.integral_congr (fun φ _=>ff θ φ)))).trans ?_)
    simp

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_target_same_two_charge_values_on_a_genuinely_marked_sphere
