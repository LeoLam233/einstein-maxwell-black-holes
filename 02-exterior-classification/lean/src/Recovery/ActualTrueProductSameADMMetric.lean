import integration_tod3.RecoveryActualSZeroOriginalMetricSlots
import integration_tod3.RestActualWrittenFoliationProducer

/-! The full forward metric trueproduct is a tensor identity on arbitrary
vectors, with lapse and shift extracted from the registered metric at the
original section, not prescribed scalar or vector input. -/
namespace EMClassification.Tod3.Recovery
open Tod4 StationaryTransform StationaryRicci ChartCovariance RestHarmonic SpinClifford
open scoped BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000

def actualRecoveryTrueSpatialPart (v : SpaceTimeModel) : SpaceModel :=
  WithLp.toLp 2 (fun i : Ix3=>v i.succ)

def actualRecoveryTrueProductShift (G : Cov2) (z : SpaceTimeModel) : SpaceModel :=
  (-restMassTrueGraphLapse G z) • actualRecoveryTrueSpatialPart (restMassTrueGraphNormal G z)

theorem actual_recovery_same_clock_normal_has_adapted_vector_split
    (N : ℝ) (n v : SpaceTimeModel) (square : N*n 0=1) :
    v=(v 0*N) • n+restSpatialToSpaceTime
      (actualRecoveryTrueSpatialPart v+v 0 • ((-N) • actualRecoveryTrueSpatialPart n)) := by
  apply PiLp.ext
  intro i
  refine Fin.cases ?_ (fun i=>?_) i
  · change v 0=(v 0*N)*n 0+0
    rw [mul_assoc,square,mul_one,add_zero]
  · change v i.succ=(v 0*N)*n i.succ+(v i.succ+v 0*(-N*n i.succ))
    ring

theorem actual_recovery_forward_true_product_same_registered_metric_all_vectors
    (G : Cov2) (z : SpaceTimeModel) (M : MetricConnectionAt G z)
    (L : (G z).det<0) (S : (G z).transpose=G z)
    (pos : ∀ u : Ix3→ℝ,u≠0→0<spinPhysicalQuadratic (restMassPhysicalSpatialBlock G z) u)
    (u v : SpaceTimeModel) :
    let N := restMassTrueGraphLapse G z
    let X := actualRecoveryTrueProductShift G z
    chartB G z u v= -N^2*u 0*v 0+
      endMatrixPair (restMassPhysicalSpatialBlock G z)
        (actualRecoveryTrueSpatialPart u+u 0 • X) (actualRecoveryTrueSpatialPart v+v 0 • X) := by
  intro N X
  let n := restMassTrueGraphNormal G z
  let S₀ (v : SpaceTimeModel) := restSpatialToSpaceTime (actualRecoveryTrueSpatialPart v+v 0 • X)
  obtain ⟨hd,_⟩ := rest_mass_actual_spacelike_written_block_has_adapted_frame G z M L S pos
  obtain ⟨_,_,unit,lo⟩ := rest_mass_true_graph_normal_really_future_and_unit G z M L hd
  have low (v : SpaceTimeModel) : chartB G z n v= -N*v 0 :=
    rest_mass_foliation_normal_covector_reads_time G _ _ z v lo
  have norm : N*n 0=1 := by
    have j := (low n).symm.trans unit
    linarith only [j]
  have vanish (v : SpaceTimeModel) : chartB G z n (S₀ v)=0 := by
    rw [low]
    change -N*0=0
    ring
  have van (v : SpaceTimeModel) : chartB G z (S₀ v) n=0 := by
    rw [M.symm,vanish]
  have rep (v : SpaceTimeModel) : v=(v 0*N) • n+S₀ v :=
    actual_recovery_same_clock_normal_has_adapted_vector_split N n v norm
  have sp : chartB G z (S₀ u) (S₀ v)=_ :=
    rest_mass_actual_spatial_lift_pair_only_true_spatial_block G z _ _
  conv_lhs => rw [rep u,rep v]
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,vanish,van,mul_zero,
    zero_add,add_zero,show chartB G z n n= -1 from unit,sp]
  ring

theorem actual_recovery_same_registered_metric_shift_dual
    (G : Cov2) (z : SpaceTimeModel) (M : MetricConnectionAt G z)
    (L : (G z).det<0) (S : (G z).transpose=G z)
    (pos : ∀ u : Ix3→ℝ,u≠0→0<spinPhysicalQuadratic (restMassPhysicalSpatialBlock G z) u)
    (v : SpaceModel) :
    chartB G z (eAxis 0) (restSpatialToSpaceTime v) =
      endMatrixPair (restMassPhysicalSpatialBlock G z) (actualRecoveryTrueProductShift G z) v := by
  have Z : actualRecoveryTrueSpatialPart (eAxis 0)=0 := by
    apply PiLp.ext
    intro i
    change (if i.succ=0 then (1:ℝ) else 0)=0
    rw [ite_eq_right (Fin.succ_ne_zero i)]
  have V : actualRecoveryTrueSpatialPart (restSpatialToSpaceTime v)=v := by
    apply PiLp.ext
    intro i
    rfl
  rw [actual_recovery_forward_true_product_same_registered_metric_all_vectors G z M L S pos]
  rw [Z,V,show eAxis (0:Ix4) 0=1 from rfl,show restSpatialToSpaceTime v 0=0 from rfl]
  simp

#print axioms actual_recovery_same_clock_normal_has_adapted_vector_split
#print axioms actual_recovery_forward_true_product_same_registered_metric_all_vectors
#print axioms actual_recovery_same_registered_metric_shift_dual
end
end EMClassification.Tod3.Recovery
