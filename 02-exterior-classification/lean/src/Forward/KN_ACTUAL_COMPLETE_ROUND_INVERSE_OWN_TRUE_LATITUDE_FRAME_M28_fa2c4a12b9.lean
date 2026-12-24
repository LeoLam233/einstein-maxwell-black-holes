import TOD2_FORWARD_KN_ACTUAL_ORIENTED_LATITUDE_OF_THE_NONSTATIC_ROUND_INVERSE_HAS_THE_SAME_FULL_PHYSICAL_ANGULAR_DERIVATIVE_M27
import TOD2_REALIZATION_KN_ACTUAL_Q_METRIC_PULL_SLOT_READ_R2

/-! Dimensional normalized round inverse vs. the full latitude metric.
The polar-angle coordinate column is dq/sin θ with q=-cos θ. -/
namespace EMClassification.Tod3.Recovery
open Set Function Inverse KNConverse
open scoped ContDiff Topology Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
local notation "E" => SpaceTimeModel

theorem kn_actual_recovered_round_metric_on_the_true_polar_columns_is_the_original_native_latitude_metric
    (P:Parameters) (x:E) (Q:axisRead 2 x∈Ioo (-1:ℝ) 1) (_rp:0<axisRead 1 x) (i j:Ix4) :
    let q:=axisRead 2 x
    let θ:=Real.arccos (-q)
    let s:=knActualPositiveLatRadius q
    let r:=axisRead 1 x
    let v:=knActualOriginalRoundLatitudePolarVelocity s (eAxis i)
    let w:=knActualOriginalRoundLatitudePolarVelocity s (eAxis j)
    knMetric (radialDelta P r) r P.spin (Real.cos θ) (Real.sin θ) v w=actualKNWrittenMetric P x i j := by
  intro q θ s r v w
  obtain ⟨_,c,t,sq,_,_⟩:=kn_actual_positive_written_latitude_gives_the_original_round_polar_point_and_every_true_angular_vector q (axisRead 3 x) Q
  have sinθ:Real.sin θ=s:=t
  have sig:sigma P r (1-q^2)=sigmaQ r P.spin (Real.cos θ):=by
    rw [show Real.cos θ= -q from c]
    unfold sigma sigmaQ radialA
    ring
  have k (a b:Ix4):(1:Matrix Ix4 Ix4 ℝ) a b=axisRead a (eAxis b):=by
    simp [Matrix.one_apply,axisRead,eAxis,eq_comm]
  have base:=kn_actual_signed_q_metric_reads_pulled_columns P 0 x (1:Matrix Ix4 Ix4 ℝ) i j
  simp only [Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one,k,zero_mul,add_zero] at base
  rw [kn_actual_BL_q_written_metric_equals_signed_zero_plus_true_radial_term,base]
  change _=(-radialDelta P r/sigma P r (1-q^2))*
    (axisRead 0 (eAxis i)-P.spin*(1-q^2)*axisRead 3 (eAxis i))*
    (axisRead 0 (eAxis j)-P.spin*(1-q^2)*axisRead 3 (eAxis j))+
    sigma P r (1-q^2)/(1-q^2)*axisRead 2 (eAxis i)*axisRead 2 (eAxis j)+
    (1-q^2)/sigma P r (1-q^2)*(radialA P r*axisRead 3 (eAxis i)-P.spin*axisRead 0 (eAxis i))*
    (radialA P r*axisRead 3 (eAxis j)-P.spin*axisRead 0 (eAxis j))+
    sigma P r (1-q^2)/radialDelta P r*axisRead 1 (eAxis i)*axisRead 1 (eAxis j)
  rw [sig,←show s^2=1-q^2 from sq,sinθ]
  unfold knMetric η ξ
  rw [show v 0=axisRead 0 (eAxis i) from rfl,show v 1=axisRead 1 (eAxis i) from rfl,
    show v 2=axisRead 2 (eAxis i)/s from rfl,show v 3=axisRead 3 (eAxis i) from rfl,
    show w 0=axisRead 0 (eAxis j) from rfl,show w 1=axisRead 1 (eAxis j) from rfl,
    show w 2=axisRead 2 (eAxis j)/s from rfl,show w 3=axisRead 3 (eAxis j) from rfl]
  simp only [div_eq_mul_inv,radialA]
  ring

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_recovered_round_metric_on_the_true_polar_columns_is_the_original_native_latitude_metric
