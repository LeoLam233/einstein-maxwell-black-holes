import integration_tod3.RecoveryActualOriginalMPOpticalBlockCancelsClockAndPotential
import TOD2_REALIZATION_MP_ACTUAL_SAME_CARTESIAN_GRADIENT_DUAL_AND_MAGNETIC_ZERO_R9

/-! All three model tensors read the same recovered finite-pole V:
g is the static metric with U=1+V, F=d(U^-1) wedge dt, and its
oriented dual is the spatial gradient-flux form of V. Arbitrary
four-velocities allowed, not only tangent vectors to standard spheres. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function StationaryRicci ChartCovariance Tod4 RestHarmonic MPCenters ConverseGlue SpinClifford
open scoped Topology ContDiff Manifold BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

theorem actual_recovery_published_MP_tensors_read_one_genuine_punctured_scalar
    {k:ℕ} (P:MPCenters k) (z:SpaceTimeModel) (hz:z∈MPregion P) :
    let V := P.mpActualSameEuclideanHarmonicDeviation
    let π := actualSingleCoulombSpatialProjection
    let U := fun y:SpaceTimeModel=>1+V (π y)
    let q := fun y=>(U y)⁻¹
    ContDiffAt ℝ ∞ q z ∧
    (∀ u v:SpaceTimeModel,matrixBilinear (MPmatrix P false z) u v=
      -((U z)^2)⁻¹*u 0*v 0+(U z)^2*(∑i:Ix3,u i.succ*v i.succ)) ∧
    (∀ u v:SpaceTimeModel,matrixBilinear (MPmatrix P true z) u v=
      (fderiv ℝ q z u)*v 0-(fderiv ℝ q z v)*u 0) ∧
    hodgeTwo (MPmatrix P false) (MPmatrix P true) z=actualSpatialPotentialFluxTwo V z := by
  intro V π U q
  let X : P.actualMPExteriorOpen := ⟨z,by change z∈(P.actualMPExteriorOpen:Set SpaceTimeModel);rwa [←P.mp_actual_published_region_is_same_native_Cartesian_exterior]⟩
  let y := (MPchartPoint P hz).2
  have picked : WithLp.ofLp (π z)=y.val := rfl
  have sid (i : Fin k) : WithLp.ofLp (π z)≠P.center i := hz i
  have old : (π z)∉range P.mpActualEuclideanCenter := by
    rintro ⟨i,h⟩
    exact sid i (congrArg (fun x:SpaceModel=>WithLp.ofLp x) h.symm)
  have vs : ContDiffAt ℝ ∞ V (π z) := (P.mp_actual_real_finite_pole_Euclidean_potential_is_same_harmonic.1).contDiffAt
    ((finite_range P.mpActualEuclideanCenter).isClosed.isOpen_compl.mem_nhds old)
  have uq : U z=P.H y := (P.mp_actual_Euclidean_label_exactly_reads_same_original_harmonic (π z)).symm.trans
    (P.actualMPAmbientH_is_original_H y)
  have pos : 0<U z := by
    change 0<1+P.mpActualSameEuclideanHarmonicDeviation (π z)
    rw [←P.mp_actual_Euclidean_label_exactly_reads_same_original_harmonic]
    exact P.actualMPAmbientH_pos _
  have us : ContDiffAt ℝ ∞ U z := contDiffAt_const.add (vs.comp z π.contDiff.contDiffAt)
  have dg : HasFDerivAt U ((fderiv ℝ V (π z)).comp π) z :=
    (((vs.differentiableAt (by simp)).hasFDerivAt.comp z π.hasFDerivAt).const_add 1)
  have dq := ((hasDerivAt_id (U z)).inv pos.ne').comp_hasFDerivAt z dg
  have dj (u : SpaceTimeModel) : fderiv ℝ V (π z) (π u)=P.dH y (MPspace u) := by
    rw [P.mp_actual_original_dH_is_same_native_gradient_contraction]
    calc
      _=∑i:Ix3,(π u i)*(fderiv ℝ V (π z) (endUnitAxis i)) := by
        conv_lhs => rw [←sum_smul_endUnitAxis (π u)]
        simp only [map_sum,map_smul,smul_eq_mul]
      _=_ := Finset.sum_congr rfl (fun i _=>by
        have gr := P.mp_actual_same_Euclidean_harmonic_gradient_is_actual_original_gradient (π z) sid i
        change fderiv ℝ V (π z) (endUnitAxis i)=P.actualMPAmbientAxisGradient y.val i at gr
        rw [gr]
        exact mul_comm _ _)
  have qj (u : SpaceTimeModel) : fderiv ℝ q z u=(-(1:ℝ)/(U z)^2)*P.dH y (MPspace u) := by
    change HasFDerivAt q _ z at dq
    rw [dq.fderiv]
    change (-(1:ℝ)/(U z)^2)*(fderiv ℝ V (π z) (π u))=_
    rw [dj]
  obtain ⟨g,F⟩ := P.mp_actual_published_Cartesian_both_tensors_are_the_same_exact_native_tensors X
  change MPmatrix P false z=P.actualMPFullNativeMetric z at g
  change MPmatrix P true z=P.actualMPFullNativeFaraday z at F
  refine ⟨us.inv pos.ne',?_,?_,?_⟩
  · intro u v
    rw [uq]
    exact actual_recovery_published_MP_metric_native_slots P z hz u v
  · intro u v
    rw [F,qj u,qj v,uq]
    have ff : matrixBilinear (P.actualMPFullNativeFaraday z) u v=chartB P.actualMPFullNativeFaraday z u v := by
      rw [chartB_eval]
      unfold matrixBilinear
      simp only [mul_assoc]
    rw [ff,P.actual_mp_cartesian_original_Faraday_bilinear X]
    change -(P.H y)^(-2:ℤ)*(P.dH y (MPspace u)*v 0-P.dH y (MPspace v)*u 0)=_
    simp only [zpow_neg,zpow_ofNat,div_eq_mul_inv]
    ring
  · have d := P.mp_actual_same_native_positive_dual_is_real_harmonic_gradient_flux X
    change physicalPointDual (P.actualMPFullNativeMetric z) (P.actualMPFullNativeFaraday z) 1=_ at d
    rw [←g,←F] at d
    ext i j
    have t := congrArg (fun A:FourMatrix=>A i j) d
    change physicalPointDual (MPmatrix P false z) (MPmatrix P true z) 1 i j=actualSpatialPotentialFluxTwo V z i j at t
    rwa [physicalPointDual_eq_coord,one_mul] at t

#print axioms actual_recovery_published_MP_tensors_read_one_genuine_punctured_scalar
end
end EMClassification.Tod3.Recovery