import TOD2_REALIZATION_KN_ACTUAL_SAME_COMPACT_CARTESIAN_REST_MASS_JETS_R5

/-! The optical orbit metric of the actual KN rest chart is Euclidean
to second order in reciprocal radius. Both the lapse and the spatial
metric have a first mass monopole; these cancel, not merely in a
directional average but in every one of the nine orbit entries. -/
namespace EMClassification.KNConverse
open Set Function Filter Topology ConverseGlue
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000

def knActualCartesianOpticalOrbitMetric (P:Parameters) (x:SpaceModel) : Matrix Ix3 Ix3 ℝ:=
  let g:=knActualCompactMetricSlots P (‖x‖⁻¹) (WithLp.ofLp (originalActualEuclideanDirection x))
  fun i j=>g 0 i.succ*g 0 j.succ-g 0 0*g i.succ j.succ

def knActualOrbitQuadraticResidualProfile (P:Parameters) (i j:Ix3) (z:ℝ×SpaceModel) : ℝ:=
  let q:=z.1
  let b:=2*P.M
  let d:ℝ:=if i=j then 1 else 0
  let A:=fun a c:Ix4=>knActualCompactResidualProfile P a c z
  q^2*A 0 i.succ*A 0 j.succ+(1-b*q-q^2*A 0 0)*A i.succ j.succ-d*(b^2+A 0 0*(1+b*q))

theorem kn_actual_real_optical_residual_profile_is_smooth_on_the_whole_sky
    (P:Parameters) (i j:Ix3) :
    ContDiffOn ℝ ∞ (knActualOrbitQuadraticResidualProfile P i j) (knActualFarProfileRoom P) := by
  have q:ContDiffOn ℝ ∞ (Prod.fst:ℝ×SpaceModel→ℝ) (knActualFarProfileRoom P):=contDiff_fst.contDiffOn
  have a:=kn_actual_same_compact_physical_residual_profiles_smooth P
  exact (((((q.pow 2).mul (a 0 i.succ)).mul (a 0 j.succ)).add
    (((contDiffOn_const.sub (contDiffOn_const.mul q)).sub ((q.pow 2).mul (a 0 0))).mul (a i.succ j.succ))).sub
      (contDiffOn_const.mul (contDiffOn_const.add ((a 0 0).mul (contDiffOn_const.add (contDiffOn_const.mul q))))))

theorem kn_actual_nine_physical_optical_coefficients_cancel_first_reciprocal_radial_order
    (P:Parameters) (x:SpaceModel) (X:originalActualRadiusDirection x∈knActualFarProfileRoom P) (i j:Ix3) :
    knActualCartesianOpticalOrbitMetric P x i j-(if i=j then 1 else 0)=
      (‖x‖⁻¹)^2*knActualOrbitQuadraticResidualProfile P i j (originalActualRadiusDirection x) := by
  let q:=‖x‖⁻¹
  let g:=knActualCompactMetricSlots P q (WithLp.ofLp (originalActualEuclideanDirection x))
  let A:=fun a b:Ix4=>knActualCompactResidualProfile P a b (originalActualRadiusDirection x)
  let b:=2*P.M
  have e (a c:Ix4):g a c=(eta a c+(if a=c then b*q else 0))+q^2*A a c:=by
    have eq:=kn_actual_same_cartesian_metric_residual_exact_second_weight P x X a c
    change g a c-(eta a c+(if a=c then b/‖x‖ else 0))=q^2*A a c at eq
    rw [div_eq_mul_inv] at eq
    linarith only [eq]
  change g 0 i.succ*g 0 j.succ-g 0 0*g i.succ j.succ-(if i=j then 1 else 0)=q^2*
    (q^2*A 0 i.succ*A 0 j.succ+(1-b*q-q^2*A 0 0)*A i.succ j.succ-
      (if i=j then 1 else 0)*(b^2+A 0 0*(1+b*q)))
  rw [e 0 i.succ,e 0 j.succ,e 0 0,e i.succ j.succ]
  by_cases s:i=j
  · subst j
    simp [eta,Fin.succ_ne_zero,Ne.symm (Fin.succ_ne_zero i)]
    ring
  · have n:i.succ≠j.succ:=fun h=>s (Fin.succ_inj.mp h)
    simp [eta,s,n,Ne.symm (Fin.succ_ne_zero i),Ne.symm (Fin.succ_ne_zero j)]
    ring

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_real_optical_residual_profile_is_smooth_on_the_whole_sky
#print axioms EMClassification.KNConverse.kn_actual_nine_physical_optical_coefficients_cancel_first_reciprocal_radial_order
