import TOD2_REALIZATION_MP_ACTUAL_SIGNED_NATIVE_ANALYTIC_ALL_ROWS_R10
import TOD2_REALIZATION_ACTUAL_PHYSICAL_CLOCK_CAUSAL_ROOT_BARRIER_R4

/-! Near each original MP root, the same causal Killing pairing
pays an actual radial/clock barrier. The bound is uniform over
the genuine entire sphere; the leading coefficient is independent
of the direction. No smoothness of causal velocities is assumed. -/
namespace EMClassification.MPCenters
open Set Filter Function KNConverse ConverseCut
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
local notation "W" => KNModelVelocity
variable {k:ℕ}

theorem mp_actual_ingoing_native_original_Killing_pairing
    (P:MPCenters k) (i:Fin k) (r:ℝ) (n:Spatial) (v:W) :
    P.mpActualSignedNativeMetric i 1 (r,n) v ((1,0),0)=
      -(r/P.mpSignedCollarDenominator i (r,n))^2 * v.1.1+
      (P.mpSignedCollarLeading i (r,n)/P.mpSignedCollarDenominator i (r,n))^2*v.1.2 := by
  simp [mpActualSignedNativeMetric,mpSignedActualRadialTime,mpSignedCollarMetricTime,
    mpSignedCollarMetricCross,spatialDot]

theorem mp_actual_ingoing_Killing_pairing_pays_uniform_true_radial_rate
    (P:MPCenters k) (i:Fin k) (C:ℝ) :
    ∃δ>0,∀(r:ℝ) (n:Spatial) (v:W),|r|<δ→
      P.mpSignedCollarDenominator i (r,n)≠0→
      0<v.1.1-C*v.1.2→P.mpActualSignedNativeMetric i 1 (r,n) v ((1,0),0)≤0→
      v.1.2≤(2/(P.mass i)^2)*|r| *(v.1.1-C*v.1.2) := by
  let m:=P.mass i
  let h:=P.actualMPRegularBase i
  let A:=fun r:ℝ=>(m+h*r)^2-C*r^2
  have m0 : 0<m:=P.mass_pos i
  have A0 : A 0=m^2 := by simp [A]
  have U : Continuous A:=by unfold A;fun_prop
  have hb : m^2/2<A 0:=by rw [A0];nlinarith only [sq_pos_of_pos m0]
  have localPrice : ∀ᶠr in 𝓝 (0:ℝ),m^2/2<A r :=
    U.continuousAt.eventually (Ioi_mem_nhds hb)
  obtain ⟨d,d0,Hd⟩:=Metric.mem_nhds_iff.mp localPrice
  refine ⟨min 1 d,lt_min zero_lt_one d0,?_⟩
  intro r n v I D F K
  have ar1:|r|<1:=I.trans_le (min_le_left _ _)
  have arD:|r|<d:=I.trans_le (min_le_right _ _)
  have a : m^2/2<A r:=Hd (by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using arD)
  let dt:=v.1.1-C*v.1.2
  have dt0:0<dt:=F
  let den:=P.mpSignedCollarDenominator i (r,n)
  have B : (m+h*r)^2 * v.1.2 - r^2*v.1.1≤0 := by
    have Z := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg den) K
    rw [P.mp_actual_ingoing_native_original_Killing_pairing i r n v] at Z
    have EqDen : den^2*(-(r/den)^2*v.1.1+((m+h*r)/den)^2*v.1.2)=
        (m+h*r)^2*v.1.2-r^2*v.1.1 := by
      field_simp [show den≠0 from D]
      ring
    have Hlead : P.mpSignedCollarLeading i (r,n)=m+h*r := by
      unfold mpSignedCollarLeading mpCollarLeading m h
      ring
    rw [Hlead] at Z
    change den^2*(-(r/den)^2*v.1.1+((m+h*r)/den)^2*v.1.2)≤0 at Z
    rwa [EqDen] at Z
  have Z : A r*v.1.2≤r^2*dt := by unfold A dt;nlinarith only [B]
  by_cases v0:v.1.2≤0
  · exact v0.trans (mul_nonneg (mul_nonneg (div_nonneg (by norm_num) (sq_nonneg m)) (abs_nonneg r)) dt0.le)
  · have R : r^2≤|r| := by
      rw [←sq_abs,pow_two]
      exact (mul_le_mul_of_nonneg_left ar1.le (abs_nonneg r)).trans_eq (mul_one _)
    have V := (mul_le_mul_of_nonneg_right a.le (le_of_lt (lt_of_not_ge v0))).trans
      (Z.trans (mul_le_mul_of_nonneg_right R dt0.le))
    have hM : 0<m^2/2:=half_pos (sq_pos_of_pos m0)
    exact calc
      v.1.2≤(|r| *dt)/(m^2/2):=(le_div_iff₀ hM).2 (by simpa only [mul_comm] using V)
      _=(2/(P.mass i)^2)*|r| *dt:=by
        change _=(2/m^2)*|r| *dt
        field_simp [(sq_pos_of_pos m0).ne']

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_ingoing_native_original_Killing_pairing
#print axioms EMClassification.MPCenters.mp_actual_ingoing_Killing_pairing_pays_uniform_true_radial_rate
