import integration_tod3.RecoveryActualRoundWrittenEval
import TOD4_ACTUAL_DUAL_CHART_R6
import TOD2_FORWARD_MP_ACTUAL_CANONICAL_DUAL_ROTATES_SIGNED_CARTESIAN_PENCIL_M9

/-! The magnetic component is not a second model comparison.  It is the Hodge dual in the very same Lorentz matrix in which the geometric and electric rows have been established.  The frame determinant is measured relative to the original physical orientation, and the ADM mass multiplies the electromagnetic two-form only once. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 KNConverse Inverse
open scoped Topology Matrix BigOperators Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8500000
local notation "E" => SpaceTimeModel
variable {M:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]

def knActualPhysicalTangentMatrix (L:E→L[ℝ]E) (B:ChartBilinear):FourMatrix:=
  Matrix.of (fun i j=>B (L (eAxis i)) (L (eAxis j)))

theorem kn_actual_any_true_spacetime_frame_whose_signed_determinant_agrees_with_the_physical_orientation_reads_the_intrinsic_spacetime_Hodge_as_its_own_pulled_Lorentz_matrix_star
    {Ω:Set M} (o:ActualOrientationOn Ω) (g F:MetricField M) (x:M) (hx:x∈Ω) (L:E→L[ℝ]TVec x):
    let χ:=extChartAt STModel x
    let V:=mfderiv STModel STModel χ x
    let J:=fluxTransferMatrix (V.comp L)
    let read:=knActualPhysicalTangentMatrix L
    (read (g x)).det<0 → 0<o.sign x (χ x)*J.det →
      physicalPointDual (read (g x)) (read (F x)) 1=read (actualOrientedDual o g F x):=by
  intro χ V J read ng positive
  let z:=χ x
  let s:=o.sign x z
  let L':=V.comp L
  have xs:x∈χ.source:=mem_extChartAt_source x
  have zx:χ.symm z=x:=χ.left_inv xs
  have u:o.sign x z=1 ∨ o.sign x z= -1:=o.sign_unit x z (χ.map_source xs) (zx.symm ▸ hx)
  have tensor(B:MetricField M):read (B x)=J.transpose*coordTensor B x z*J:=by
    ext i j
    have r:=fluxTransferMatrix_pair (coordTensor B x) z L' i j
    rw [chartB_physical] at r
    change (J.transpose*coordTensor B x z*J) i j=B (χ.symm z)
      (mfderiv STModel STModel χ.symm z (V (L (eAxis i)))) (mfderiv STModel STModel χ.symm z (V (L (eAxis j)))) at r
    have both(v:E):mfderiv STModel STModel χ.symm z (V (L v))=L v:=physicalTangent_chart_right_inverse_at_source x x xs (L v)
    rw [both,both,zx] at r
    exact r.symm
  have gdet:(coordTensor g x z).det<0:=by
    have h:=ng
    rw [tensor g,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose] at h
    by_contra! hn
    exact (not_lt_of_ge (show 0≤J.det*(coordTensor g x z).det*J.det by
      rw [mul_right_comm];exact mul_nonneg (mul_self_nonneg _) hn)) h
  have cov:=physicalPointDual_covariant (coordTensor g x z) (read (g x)) (coordTensor F x z) (read (F x)) J 1 s
    (Or.inl rfl) u gdet ng (tensor g) (tensor F) (by simpa only [one_mul] using positive)
  rw [cov]
  ext i j
  have w:=fluxTransferMatrix_pair (fun _=>physicalPointDual (coordTensor g x z) (coordTensor F x z) s) z L' i j
  have act := actualOrientedDual_eval o g F x (L (eAxis i)) (L (eAxis j))
  change read (actualOrientedDual o g F x) i j =
    chartB (fun _ => physicalPointDual (coordTensor g x z) (coordTensor F x z) s) z
      (L' (eAxis i)) (L' (eAxis j)) at act
  exact w.trans act.symm

private theorem kn_actual_physical_polar_scaled_two_matrix_evaluates_on_all_true_columns
    (c:ℝ) (L:E→L[ℝ]E) (B:ChartBilinear) (v w:E):
    frameTwoEval (c • knActualPhysicalTangentMatrix L B) v.ofLp w.ofLp=c*B (L v) (L w):=by
  have exp (a:E):L a=∑i:Ix4,a i • L (eAxis i):=by
    calc L a=L (∑i:Ix4,a i • eAxis i):=congrArg L (sum_smul_eAxis a).symm
         _=_:=by simp only [map_sum,map_smul]
  rw [frameTwoEval_read,exp v,exp w]
  simp only [knActualPhysicalTangentMatrix,Matrix.smul_apply,Matrix.of_apply,map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum]
  conv_rhs=>rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>by ring))

theorem kn_actual_the_genuine_physical_cylinder_metric_and_its_single_radial_electric_measurement_determine_every_velocity_pair_of_the_mass_scaled_imaginary_second_Maxwell_tensor_at_that_same_oriented_spacetime_event
    {Ω:Set M} (o:ActualOrientationOn Ω) (g F:MetricField M) (x:M) (hx:x∈Ω)
    (L:E→L[ℝ]TVec x) (m Δ a s:ℝ) (d:Δ≠0) (sp:0<s):
    let χ:=extChartAt STModel x
    let V:=mfderiv STModel STModel χ x
    let J:=fluxTransferMatrix (V.comp L)
    let read:=knActualPhysicalTangentMatrix L
    0<o.sign x (χ x)*J.det →
    read (g x)=actualRoundCylinderMetricMatrix Δ a s →
    m • read (F x)=actualKNSeedElectricTwo →
      ∀v w:E,m*actualOrientedDual o g F x (L v) (L w)=
        s*wedgeEval (fun z:Inverse.V4=>z 2) (fun z=>z 3-a*z 0) v.ofLp w.ofLp:=by
  intro χ V J read positive metric electric
  have cn:(read (g x)).det<0:=by
    rw [metric,actual_round_q_phase_metric_read Δ a s sp.ne',Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,
      actual_round_q_phase_jacobian_det,actual_round_q_product_det Δ (s^2) d (pow_ne_zero _ sp.ne')]
    nlinarith only [sq_pos_of_pos sp]
  have own:=kn_actual_any_true_spacetime_frame_whose_signed_determinant_agrees_with_the_physical_orientation_reads_the_intrinsic_spacetime_Hodge_as_its_own_pulled_Lorentz_matrix_star o g F x hx L cn positive
  have linear:physicalPointDual (read (g x)) (m • read (F x)) 1=m • physicalPointDual (read (g x)) (read (F x)) 1:=by
    simpa only [zero_smul,add_zero] using MPCenters.actual_positive_physical_dual_is_linear_same_metric (read (g x)) (read (F x)) 0 m 0
  have sameStar : physicalPointDual (read (g x)) (read (F x)) 1 = read (actualOrientedDual o g F x) := own
  have mag : physicalPointDual (read (g x)) (m • read (F x)) 1 =
      actualRoundCylinderMagneticMatrix a s := by
    rw [electric,metric,actual_round_same_cylinder_hodge Δ a s d sp]
  have magnetic : m • read (actualOrientedDual o g F x)=actualRoundCylinderMagneticMatrix a s :=
    (congrArg (fun v:FourMatrix=>m • v) sameStar.symm).trans (linear.symm.trans mag)
  intro v w
  have row : frameTwoEval (m • read (actualOrientedDual o g F x)) v.ofLp w.ofLp =
      m*actualOrientedDual o g F x (L v) (L w) :=
    kn_actual_physical_polar_scaled_two_matrix_evaluates_on_all_true_columns m L (actualOrientedDual o g F x) v w
  exact row.symm.trans ((congrArg (fun B:FourMatrix=>frameTwoEval B v.ofLp w.ofLp) magnetic).trans
    (actual_round_transformed_magnetic_arbitrary a s v.ofLp w.ofLp))

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_genuine_physical_cylinder_metric_and_its_single_radial_electric_measurement_determine_every_velocity_pair_of_the_mass_scaled_imaginary_second_Maxwell_tensor_at_that_same_oriented_spacetime_event
