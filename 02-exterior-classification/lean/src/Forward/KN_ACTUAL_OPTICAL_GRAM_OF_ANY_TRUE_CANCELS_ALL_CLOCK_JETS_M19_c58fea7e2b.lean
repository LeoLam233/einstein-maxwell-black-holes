import TOD2_FORWARD_KN_ACTUAL_ORBIT_METRIC_CANCELS_THE_ENTIRE_MASS_MONOPOLE_IN_EVERY_SPATIAL_SLOT_M18
import integration_tod3.RecoveryActualOriginalMPOpticalBlockCancelsClockAndPotential

/-! Algebraic transformation law with arbitrary shift, lapse and
angular frame: the optical Schur block is independent of every
derivative of the clock on the chosen section. -/
namespace EMClassification.KNConverse
open Set Function Topology
open scoped ContDiff Manifold Topology BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
local notation "E" => SpaceTimeModel

theorem kn_actual_stationary_Schur_tensor_loses_all_time_components_under_arbitrary_spatial_marking
    (G:Cov2) (z:E) (sym:∀a:Ix3,G z a.succ 0=G z 0 a.succ)
    (c:ℝ) (v w:E) :
    -(chartB G z (c • eAxis 0) (c • eAxis 0))*chartB G z v w+
      chartB G z (c • eAxis 0) v*chartB G z (c • eAxis 0) w =
      c^2*∑i:Ix3,∑j:Ix3,v i.succ*(G z 0 i.succ*G z 0 j.succ-G z 0 0*G z i.succ j.succ)*w j.succ := by
  have h1:G z 1 0=G z 0 1:=sym 0
  have h2:G z 2 0=G z 0 2:=sym 1
  have h3:G z 3 0=G z 0 3:=sym 2
  simp only [map_smul,_root_.smul_apply,smul_eq_mul,chartB_eval,Fin.sum_univ_four,Fin.sum_univ_three]
  simp [eAxis,h1,h2,h3]
  ring

theorem kn_actual_full_native_shifted_Cartesian_optical_tensor_transforms_by_the_real_spatial_Gram
    (P:Parameters) (z:E) (L:Ix4→E) (c:ℝ) (t:L 0=c • eAxis 0) (i j:Ix3) :
    let g:=fun a b=>chartB (knActualCompactWrittenMetric P) z (L a) (L b);
    -(g 0 0)*g i.succ j.succ+g 0 i.succ*g 0 j.succ =
      c^2*∑a:Ix3,∑b:Ix3,L i.succ a.succ*knActualCartesianOpticalOrbitMetric P (spatialOf z) a b*L j.succ b.succ := by
  intro g
  change -(chartB _ z (L 0) (L 0))*chartB _ z (L i.succ) (L j.succ)+
    chartB _ z (L 0) (L i.succ)*chartB _ z (L 0) (L j.succ)=_
  rw [t]
  apply kn_actual_stationary_Schur_tensor_loses_all_time_components_under_arbitrary_spatial_marking
  intro a
  rfl

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_stationary_Schur_tensor_loses_all_time_components_under_arbitrary_spatial_marking
#print axioms EMClassification.KNConverse.kn_actual_full_native_shifted_Cartesian_optical_tensor_transforms_by_the_real_spatial_Gram
