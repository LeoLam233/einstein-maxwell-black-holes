import TOD4_HORIZONTAL_ACTUAL_REGISTERED_REPACK_R3
import integration_tod3.RecoveryActualThetaPrimitiveAfterSameCurvatureZero
import integration_tod3.RecoveryActualSZeroStationaryInverse
import TOD2_REALIZATION_ACTUAL_SAME_ADM_BLOCK_GIVES_FUTURE_UNIT_LAPSE_R5

/-! Section 9, forward direction. In the actual section chart, read the
registered transformed metric itself using the single primitive prescribed
by the original g, at cos(t)=0. This does not start with a KN or MP model. -/
namespace EMClassification.Tod3.Recovery
open Tod4 StationaryTransform StationaryRicci ConverseGlue Matrix
open scoped BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000

theorem actual_recovery_same_rank_metric_axis_formula
    (g : R4) (w : V4) (D : ℝ) (i j : Ix4) :
    actualRankMetric g stationTime w D i j =
      D*(g i j+(w i/D)*g 0 j+(w j/D)*g i 0+(w i/D)*(w j/D)*g 0 0) := by
  let A := actualRankA stationTime w D
  have T : stationTime=frameUnit 0 := by
    funext k
    simp [stationTime,frameUnit,Pi.single_apply]
  have C (k : Ix4) : A *ᵥ frameUnit k = frameUnit k+(w k/D) • frameUnit 0 := by
    change actualRankA stationTime w D *ᵥ frameUnit k=_
    rw [actualHorizontalRank_mulVec,T]
    simp [frameUnit,Pi.single_apply,mul_ite]
  change D*((A.transpose*g*A) i j)=_
  rw [←frameTwoEval_axes (A.transpose*g*A) i j,frameTwoEval_pull,C,C]
  simp only [frameTwoEval_add_left,frameTwoEval_add_right,frameTwoEval_smul_left,
    frameTwoEval_smul_right,frameTwoEval_axes]
  ring

theorem actual_recovery_registered_zero_angle_spatial_and_time
    (g : Cov2) (U : SpaceTimeModel→ℂ) (w : ℝ→SpaceTimeModel→V4) (x : SpaceTimeModel)
    (f : ℝ) (ff : g x 0 0 = -f) (fs : 1-f≠0) (U0 : U x≠0)
    (S : ∀ i j,g x i j=g x j i)
    (Wt : w (Real.pi/2) x 0=1-registeredAngleD U (Real.pi/2) x)
    (Ws : ∀ i : Ix3,w (Real.pi/2) x i.succ=
      -(registeredAngleD U (Real.pi/2) x/(1-f))*g x 0 i.succ) :
    let D := registeredAngleD U (Real.pi/2) x
    let G := registeredAngleMetric g U w (Real.pi/2) x
    G 0 0= -f/D ∧
      (∀ i : Ix3,G 0 i.succ=g x 0 i.succ/(1-f) ∧ G i.succ 0=G 0 i.succ) ∧
      (∀ i j : Ix3,G i.succ j.succ =
        D*(g x i.succ j.succ-(2-f)/(1-f)^2*g x 0 i.succ*g x 0 j.succ)) ∧
      (∀ i : Ix3,w (Real.pi/2) x i.succ= -D*G 0 i.succ) := by
  intro D G
  have d : D≠0 := by
    change Complex.normSq (chiAngle (U x) (Real.pi/2))≠0
    rw [KNConverse.kn_sZero_actual_angle_uses_U]
    exact (Complex.normSq_pos.mpr U0).ne'
  have W0 : w (Real.pi/2) x 0=1-D := Wt
  have W (i : Ix3) : w (Real.pi/2) x i.succ= -(D/(1-f))*g x 0 i.succ := Ws i
  have E (i j : Ix4) : G i j =
      D*(g x i j+(w (Real.pi/2) x i/D)*g x 0 j+
        (w (Real.pi/2) x j/D)*g x i 0+
        (w (Real.pi/2) x i/D)*(w (Real.pi/2) x j/D)*g x 0 0) :=
    actual_recovery_same_rank_metric_axis_formula (g x) _ D i j
  have At (i : Ix3) : G 0 i.succ=g x 0 i.succ/(1-f) := by
    rw [E,W0,W,ff]
    field_simp [d,fs]
    ring
  refine ⟨?_,fun i=>⟨At i,?_⟩,?_,?_⟩
  · rw [E,W0,ff]
    field_simp [d]
    ring
  · rw [At,E,W0,W,S i.succ 0,ff]
    field_simp [d,fs]
    ring
  · intro i j
    rw [E,W,W,S i.succ 0,ff]
    field_simp [d,fs]
    ring
  · intro i
    rw [At,W]
    ring

#print axioms actual_recovery_same_rank_metric_axis_formula
#print axioms actual_recovery_registered_zero_angle_spatial_and_time
end
end EMClassification.Tod3.Recovery
