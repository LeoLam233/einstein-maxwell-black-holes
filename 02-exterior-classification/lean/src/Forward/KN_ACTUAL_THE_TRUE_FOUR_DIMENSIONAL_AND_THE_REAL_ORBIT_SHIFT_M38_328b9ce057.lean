import TOD2_FORWARD_KN_ACTUAL_THE_GENUINE_ROUND_DEVELOPMENT_DETERMINES_EVERY_POLAR_SPATIAL_GRAM_SLOT_WITHOUT_AN_ASSUMED_CYLINDER_METRIC_M37
import integration_tod3.RecoveryActualTrueProductSameADMMetric
import integration_tod3.RecoveryActualRoundFieldRecognition

/-! Actual transformed tensor, actual ADM normal and shift. The
induced three-metric and the affine spin give all ten spacetime
entries. w(T) and the true dual of X on the section give the
horizontal primitive on all four tangent legs. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Inverse KNConverse Tod4 StationaryTransform StationaryRicci RestHarmonic
  ChartCovariance SpinClifford PairedGeometry
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4900000
local notation "E" => SpaceTimeModel

theorem kn_actual_original_frame_matrix_on_real_coordinate_vectors_equals_the_continuous_tensor_on_the_same_vectors
    (G:Cov2) (x:E) (v w:Inverse.V4):
    frameTwoEval (G x) v w=chartB G x (WithLp.toLp 2 v) (WithLp.toLp 2 w) := by
  rw [frameTwoEval_read,chartB_eval]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl (fun j _=>by change _=G x i j*(v i*w j);ring)

theorem kn_actual_true_induced_three_metric_true_shift_and_lapse_recover_the_transformed_angular_four_tensor_in_every_tangent_pair
    (G:Cov2) (x:E) (a θ φ N:ℝ) (conn:MetricConnectionAt G x) (lor:(G x).det<0) (sym:(G x).transpose=G x)
    (pos:∀v:Tangent,v≠0→0<spinPhysicalQuadratic (restMassPhysicalSpatialBlock G x) v)
    (np:restMassTrueGraphLapse G x=N)
    (X:actualRecoveryTrueProductShift G x=WithLp.toLp 2 (![0,0,-a]:Tangent))
    (three:∀v w:SpaceModel,endMatrixPair (restMassPhysicalSpatialBlock G x) v w=
      (v 0/N)*(w 0/N)+v 1*w 1+(Real.sin θ)^2*v 2*w 2)
    (v w:Inverse.V4):
    frameTwoEval (G x) v w= -N^2*v 0*w 0+(v 1/N)*(w 1/N)+
      dot3 (actualRoundCylAngularVelocity a θ φ v) (actualRoundCylAngularVelocity a θ φ w) := by
  rw [kn_actual_original_frame_matrix_on_real_coordinate_vectors_equals_the_continuous_tensor_on_the_same_vectors,
    actual_recovery_forward_true_product_same_registered_metric_all_vectors G x conn lor sym pos,np,X,three,actual_round_angular_velocity_pair]
  change -N^2*v 0*w 0+(((v 1+v 0*0)/N)*((w 1+w 0*0)/N)+(v 2+v 0*0)*(w 2+w 0*0)+
    (Real.sin θ)^2*(v 3+v 0*(-a))*(w 3+w 0*(-a)))=_
  ring

theorem kn_actual_native_primitive_normalization_and_its_three_horizontal_reads_determine_the_same_rank_one_stationary_inverse
    (r a θ φ N:ℝ) (h:SpinRealMatrix) (X:SpaceModel) (w:Inverse.V4)
    (three:∀v t:SpaceModel,endMatrixPair h v t=(v 0/N)*(t 0/N)+v 1*t 1+(Real.sin θ)^2*v 2*t 2)
    (shift:X=WithLp.toLp 2 (![0,0,-a]:Tangent))
    (w0:w 0=1-Dscale r a (Real.cos θ))
    (spatial:∀i:Ix3,w i.succ= -(Dscale r a (Real.cos θ))*endMatrixPair h X (endUnitAxis i)) (v:Inverse.V4):
    actualRoundWrittenPrimitive w v=v 0-Dscale r a (Real.cos θ)*(v 0+
      dot3 ((-a) • actualRoundAngularPhi θ φ) (v 2 • actualRoundAngularTheta θ φ+v 3 • actualRoundAngularPhi θ φ)) := by
  let D:=Dscale r a (Real.cos θ)
  have axes (i:Ix3):endMatrixPair h X (endUnitAxis i)=
      -a*(Real.sin θ)^2*(endUnitAxis i) 2:=by
    rw [three,shift]
    change (0/N)*((endUnitAxis i) 0/N)+0*(endUnitAxis i) 1+(Real.sin θ)^2*(-a)*(endUnitAxis i) 2=_
    ring
  have u1:w 1=0:=by
    have hh:=spatial 0;rw [axes] at hh
    simpa [endUnitAxis] using hh
  have u2:w 2=0:=by
    have hh:=spatial 1;rw [axes] at hh
    simpa [endUnitAxis] using hh
  have u3:w 3=D*a*(Real.sin θ)^2:=by
    have t:=spatial 2;rw [axes] at t
    simpa [D,endUnitAxis,mul_assoc] using t
  let z:=actualRoundAngularPhi θ φ
  let t:=actualRoundAngularTheta θ φ
  have pair:=actual_round_angular_metric_all_slots θ φ
  have tq:dot3 z t=0:=by
    have h':dot3 z t=dot3 t z:=by unfold dot3;ring
    exact h'.trans pair.2.2.2.1
  have zz:dot3 z z=(Real.sin θ)^2:=pair.2.2.1
  have eval:dot3 ((-a) • z) (v 2 • t+v 3 • z)= -a*v 2*dot3 z t-a*v 3*dot3 z z:=by
    simp only [dot3,Pi.smul_apply,Pi.add_apply,smul_eq_mul];ring
  rw [actual_round_written_primitive_eval,Fin.sum_univ_four,w0,u1,u2,u3,show dot3 _ _=_ from eval,tq,zz]
  dsimp only [D]
  ring

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_true_induced_three_metric_true_shift_and_lapse_recover_the_transformed_angular_four_tensor_in_every_tangent_pair
#print axioms EMClassification.Tod3.Recovery.kn_actual_native_primitive_normalization_and_its_three_horizontal_reads_determine_the_same_rank_one_stationary_inverse
