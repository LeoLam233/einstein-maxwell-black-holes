import TOD2_REALIZATION_KN_ACTUAL_SIGNED_QCHART_ROOT_EQUATIONS
import TOD2_REALIZATION_KN_TRUE_DYONIC_MODEL_ELECTROVAC

/-! Actual analyticity entry for the signed model with any fixed real
charge phase, not restricted to pure electric. Positivity is true
same-metric det outside and at the root. -/
namespace EMClassification.KNConverse
open Set
open scoped Topology
noncomputable section
set_option autoImplicit false

def knActualChargePhaseOnWrittenField (q:ℂ) (g F:Cov2) : Cov2 := fun y i j =>
  q.re*F y i j-q.im*hodgeTwo g F y i j

def knActualSignedQDyonic (P:Parameters) (ε Qe Qm:ℝ) : Cov2 :=
  knActualChargePhaseOnWrittenField (physicalKNChargePhase Qe Qm)
    (knOriginalSignedQMetric P ε) (knOriginalWrittenElectricField P)

theorem kn_actual_signed_Q_dyonic_analytic
    (P:Parameters) (ε Qe Qm:ℝ) (he:ε^2=1) (x:SpaceTimeModel)
    (hr:0<axisRead 1 x) (hS:0<1-(axisRead 2 x)^2) (i j:Ix4) :
    AnalyticAt ℝ (fun y=>knActualSignedQDyonic P ε Qe Qm y i j) x := by
  let g := knOriginalSignedQMetric P ε
  let F := knOriginalWrittenElectricField P
  have G := kn_actual_signed_Q_analytic_slots P ε x hr hS
  have FP := kn_actual_signed_Q_electric_Faraday_analytic P x hr
  have V : (g x).det<0 := by
    change (knOriginalSignedQMetric P ε x).det<0
    rw [kn_actual_signed_q_metric_det P ε x he hS hr]
    exact neg_neg_of_pos (pow_pos (kn_actual_Q_positiveSigma P x hr) 2)
  obtain ⟨D,I⟩ := kn_actual_analytic_inverse_and_det g x G V.ne
  have A := original_actual_Faraday_star_analytic g F x i j I FP D (neg_pos.mpr V)
  exact (analyticAt_const.mul (FP i j)).sub (analyticAt_const.mul A)

theorem kn_actual_signed_Q_same_dyonic_equations_continue_through_root
    (P:Parameters) (ε Qe Qm:ℝ) (he:ε^2=1) (x:SpaceTimeModel) (ρ:ℝ)
    (ρ0:0<ρ) (ρp:ρ<outer P)
    (root:axisRead 1 x=outer P) (S:0<1-(axisRead 2 x)^2)
    (ext:∀ z∈actualKNPositiveOrientationBox (outer P),
      EinsteinMaxwellAt (knOriginalSignedQMetric P ε) (knActualSignedQDyonic P ε Qe Qm) z) :
    ∀ r∈Ioo (-ρ) ρ,EinsteinMaxwellAt (knOriginalSignedQMetric P ε) (knActualSignedQDyonic P ε Qe Qm)
      (knActualSignedQRootLine x r) := by
  let z := knActualSignedQRootLine x
  let g := knOriginalSignedQMetric P ε
  let F := knActualSignedQDyonic P ε Qe Qm
  let L : ℝ →L[ℝ] SpaceTimeModel := ContinuousLinearMap.toSpanSingleton ℝ (eAxis 1)
  have zA : AnalyticOnNhd ℝ z (Ioo (-ρ) ρ) := by
    intro r _
    change AnalyticAt ℝ (fun r:ℝ=>x+L r) r
    exact analyticAt_const.add (L.analyticAt r)
  have Q (r:ℝ) : 0<1-(axisRead 2 (z r))^2 := by
    rw [(kn_actual_signed_Q_root_line_reads_radial x r).2]
    exact S
  have R (r:ℝ) (hr:r∈Ioo (-ρ) ρ) : 0<axisRead 1 (z r) := by
    rw [(kn_actual_signed_Q_root_line_reads_radial x r).1,root]
    have B := hr.1
    linarith
  have G (r:ℝ) (hr:r∈Ioo (-ρ) ρ) (i j:Ix4) : AnalyticAt ℝ (fun y=>g y i j) (z r) :=
    kn_actual_signed_Q_analytic_slots P ε (z r) (R r hr) (Q r) i j
  have V (r:ℝ) (hr:r∈Ioo (-ρ) ρ) : (g (z r)).det<0 := by
    change (knOriginalSignedQMetric P ε (z r)).det<0
    rw [kn_actual_signed_q_metric_det P ε (z r) he (Q r) (R r hr)]
    exact neg_neg_of_pos (pow_pos (kn_actual_Q_positiveSigma P (z r) (R r hr)) 2)
  have I (r:ℝ) (hr:r∈Ioo (-ρ) ρ) :=
    kn_actual_analytic_inverse_and_det g (z r) (G r hr) (V r hr).ne
  apply original_analytic_collar_continues_same_physical_EM g F z ρ ρ0 zA G
    (fun r hr=>(I r hr).2)
    (fun r hr i j=>kn_actual_signed_Q_dyonic_analytic P ε Qe Qm he (z r) (R r hr) (Q r) i j)
    (fun r hr=>⟨(I r hr).1,neg_pos.mpr (V r hr)⟩)
  intro r hr
  apply ext
  change outer P<axisRead 1 (z r) ∧ axisRead 2 (z r)∈Ioo (-1:ℝ) 1
  rw [(kn_actual_signed_Q_root_line_reads_radial x r).1,root,
    (kn_actual_signed_Q_root_line_reads_radial x r).2]
  refine ⟨lt_add_of_pos_right _ hr.1,?_⟩
  have B : (axisRead 2 x)^2<1 := by linarith
  exact ⟨by nlinarith only [B,sq_nonneg (axisRead 2 x+1)],
    by nlinarith only [B,sq_nonneg (axisRead 2 x-1)]⟩

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_signed_Q_dyonic_analytic
#print axioms EMClassification.KNConverse.kn_actual_signed_Q_same_dyonic_equations_continue_through_root
