import TOD2_REALIZATION_MP_ACTUAL_Q_SPHERE_OBSERVATIONS_AND_COLUMNS_ANALYTIC_R3
import TOD2_REALIZATION_MP_ACTUAL_SIGNED_NATIVE_ANALYTIC_ALL_ROWS_R10
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_Q_CANONICAL_PRODUCT_MAP_R2

/-! Actual continuation on the true radial chart only: all
spacetime derivatives are taken before restriction to a fixed
q, azimuth and time. The positive-side physical equations are
the only remaining input to the signed electrovac collar. -/
namespace EMClassification.MPCenters
open Set Function Filter Matrix KNConverse TopologicalSpace
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
local notation "E" => SpaceTimeModel
variable {k:ℕ}

theorem mp_actual_signed_Q_metric_and_Faraday_full_coordinate_analytic
    (P:MPCenters k) (i:Fin k) (ε:ℝ) (z:E) (Q:axisRead 2 z∈Ioo (-1:ℝ) 1)
    (N:P.mpSignedCollarDenominator i (mpActualSignedQPoint z)≠0)
    (S:∀j:Fin k,j≠i→P.actualMPBlowupPosition i (mpActualSignedQPoint z).1
      (mpActualSignedQPoint z).2≠P.center j) :
    (∀a b:Ix4,AnalyticAt ℝ (fun y=>P.mpActualSignedQMetric i ε y a b) z) ∧
    (∀a b:Ix4,AnalyticAt ℝ (fun y=>P.mpActualSignedQFaraday i ε y a b) z) := by
  have hz : ∀ᶠ y in 𝓝 z,axisRead 2 y∈Ioo (-1:ℝ) 1 :=
    (axisRead 2).continuous.continuousAt.eventually (Ioo_mem_nhds Q.1 Q.2)
  obtain ⟨qa,ua⟩:=mp_actual_signed_Q_frame_base_and_all_columns_analytic z Q
  have H (a b:Ix4):=P.mp_actual_signed_native_metric_and_Faraday_analytic_along_same_moving_columns
    i ε z mpActualSignedQPoint (fun y=>mpActualSignedQColumn y (eAxis a))
    (fun y=>mpActualSignedQColumn y (eAxis b)) qa (ua (eAxis a)) (ua (eAxis b)) N S
  refine ⟨fun a b=>?_,fun a b=>(H a b).2⟩
  apply (H a b).1.congr
  exact hz.mono (fun y Y=>P.mp_actual_signed_Q_metric_reads_same_native_tangent_rows i ε y a b Y)

def mpActualSignedQPhysicalTailRoom (a b:ℝ) : Opens E :=
  knActualNativeQRoom (knSignedOpenRadial a b)

theorem mp_actual_signed_Q_true_equations_continue_from_same_positive_exterior
    (P:MPCenters k) (i:Fin k) (ε ρ:ℝ) (eps:ε^2=1) (ρ0:0<ρ)
    (H:∀r:ℝ,∀n:KNUnitDirection,|r|<ρ→
      (∀j:Fin k,j≠i→P.actualMPBlowupPosition i r n.val≠P.center j) ∧
      0<P.mpSignedCollarDenominator i (r,n.val))
    (positive:∀(z:E),z∈(mpActualSignedQPhysicalTailRoom 0 ρ:Set E)→
       EinsteinMaxwellAt (P.mpActualSignedQMetric i ε) (P.mpActualSignedQFaraday i ε) z) :
    ∀(z:E),z∈(mpActualSignedQPhysicalTailRoom (-ρ) ρ:Set E)→
       EinsteinMaxwellAt (P.mpActualSignedQMetric i ε) (P.mpActualSignedQFaraday i ε) z := by
  intro z Z
  let g:=P.mpActualSignedQMetric i ε
  let F:=P.mpActualSignedQFaraday i ε
  let r:=axisRead 1 z
  let L:=fun t:ℝ=>z+(t-r) • eAxis 1
  have LL (t:ℝ) : axisRead 1 (L t)=t := by
    rw [show axisRead 1 (L t) = axisRead 1 z + (t-r) * axisRead 1 (eAxis 1) by simp only [L,map_add,map_smul,smul_eq_mul]]
    have e : axisRead 1 (eAxis 1) = 1 := by
      change (if (1:Ix4)=1 then (1:ℝ) else 0) = 1
      exact ite_eq_left rfl
    rw [e,mul_one]
    change r + (t-r) = t
    ring
  have lq (t:ℝ) : axisRead 2 (L t)=axisRead 2 z := by
    simp [L,map_add,map_smul,axisRead,eAxis]
  have lp (t:ℝ) : axisRead 3 (L t)=axisRead 3 z := by
    simp [L,map_add,map_smul,axisRead,eAxis]
  have A : AnalyticOnNhd ℝ L (Ioo (-ρ) ρ) := by
    intro t _
    let J:ℝ→L[ℝ]E:=(ContinuousLinearMap.id ℝ ℝ).smulRight (eAxis 1)
    have K : AnalyticAt ℝ (fun s:ℝ=>s-r) t:=analyticAt_id.sub analyticAt_const
    exact analyticAt_const.add ((J.analyticAt (t-r)).comp (f:=fun s:ℝ=>s-r) K)
  have W (t:ℝ) : mpActualSignedQPoint (L t)=(t,knActualPositiveLatSphere (axisRead 2 z) (axisRead 3 z)) := by
    unfold mpActualSignedQPoint
    rw [LL,lq,lp]
  let n:KNUnitDirection:=⟨knActualPositiveLatSphere (axisRead 2 z) (axisRead 3 z),
    (kn_original_positive_latitude_radius_and_unit (axisRead 2 z) (axisRead 3 z) Z.2).2.2⟩
  have N (t:ℝ) (T:t∈Ioo (-ρ) ρ) :
      P.mpSignedCollarDenominator i (mpActualSignedQPoint (L t))≠0 :=
    (show 0<P.mpSignedCollarDenominator i (mpActualSignedQPoint (L t)) by
      rw [W];exact (H t n (abs_lt.mpr T)).2).ne'
  have Sep (t:ℝ) (T:t∈Ioo (-ρ) ρ) (j:Fin k) (J:j≠i) :
      P.actualMPBlowupPosition i (mpActualSignedQPoint (L t)).1 (mpActualSignedQPoint (L t)).2≠P.center j := by
    rw [W]
    exact (H t n (abs_lt.mpr T)).1 j J
  have B (t:ℝ) (T:t∈Ioo (-ρ) ρ) := P.mp_actual_signed_Q_metric_and_Faraday_full_coordinate_analytic
    i ε (L t) ((lq t).symm ▸ Z.2) (N t T) (Sep t T)
  have Det (t:ℝ) (T:t∈Ioo (-ρ) ρ) : (g (L t)).det<0 := by
    change (P.mpActualSignedQMetric i ε (L t)).det<0
    rw [P.mp_actual_signed_Q_metric_true_determinant i ε eps (L t) ((lq t).symm ▸ Z.2) (N t T)]
    have V : P.mpSignedCollarMetricAngular i (mpActualSignedQPoint (L t))≠0 := pow_ne_zero _ (N t T)
    exact neg_lt_zero.mpr (sq_pos_of_ne_zero V)
  have I (t:ℝ) (T:t∈Ioo (-ρ) ρ) :=
    kn_actual_analytic_inverse_and_det g (L t) (B t T).1 (Det t T).ne
  have E₀ : ∀t∈Ioo (0:ℝ) ρ,EinsteinMaxwellAt g F (L t) := by
    intro t T
    apply positive
    change axisRead 1 (L t)∈Ioo (0:ℝ) ρ ∧ axisRead 2 (L t)∈Ioo (-1:ℝ) 1
    rw [LL,lq]
    exact ⟨T,Z.2⟩
  have p := original_analytic_collar_continues_same_physical_EM g F L ρ ρ0 A
    (fun t T=>(B t T).1) (fun t T=>(I t T).2) (fun t T=>(B t T).2)
    (fun t T=>⟨(I t T).1,neg_pos.mpr (Det t T)⟩) E₀ r Z.1
  have same : L r=z := by simp [L]
  exact same ▸ p

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_signed_Q_metric_and_Faraday_full_coordinate_analytic
#print axioms EMClassification.MPCenters.mp_actual_signed_Q_true_equations_continue_from_same_positive_exterior
