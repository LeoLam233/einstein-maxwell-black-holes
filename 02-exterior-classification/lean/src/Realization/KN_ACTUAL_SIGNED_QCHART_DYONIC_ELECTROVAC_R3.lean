import TOD2_REALIZATION_KN_ACTUAL_SIGNED_QCHART_DYONIC_ANALYTIC
import TOD2_REALIZATION_KN_ACTUAL_SIGNED_QCHART_PHYSICAL_ELECTROVAC_R5
import TOD2_REALIZATION_ORIGINAL_PHYSICAL_EQUATION_CONTINUITY_R4

/-! Same true independently signed two-charge model through both
original signed q collars. The time/azimuth coframe determinant is
positive, so the magnetic charge sign is unchanged by this pullback. -/
namespace EMClassification.KNConverse
open Set EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryTransform
open EMClassification.ConverseGlue
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false

theorem kn_actual_phase_reads_original_written_charged_pencil
    (P:Parameters) (Qe Qm:ℝ) (x:SpaceTimeModel)
    (hx:x∈actualKNPositiveOrientationBox (outer P)) :
    knDyonicOriginalWrittenFaraday P Qe Qm x=
      knActualChargePhaseOnWrittenField (physicalKNChargePhase Qe Qm)
        (actualKNWrittenMetric P) (knOriginalWrittenElectricField P) x := by
  let g := actualKNWrittenMetric P
  let A := actualKNWrittenEM P
  let q := physicalKNChargePhase Qe Qm
  have F := kn_original_written_pencil_real_is_electric_curvature P x hx
  have D := (kn_offshell_actual_Ernst_and_EM_self_dual P x hx).2.1
  ext i j
  change (q*A x i j).re=q.re*knOriginalWrittenElectricField P x i j-
    q.im*hodgeTwo g (knOriginalWrittenElectricField P) x i j
  have FR := congrArg (fun M:Matrix Ix4 Ix4 ℝ=>M i j) F
  change (A x i j).re=knOriginalWrittenElectricField P x i j at FR
  have FI : hodgeTwo g (knOriginalWrittenElectricField P) x i j=(A x i j).im := by
    unfold hodgeTwo raiseTwo
    have D0 := congrArg (fun M:Matrix Ix4 Ix4 ℝ=>M i j) D
    change hodgeTwo g (readRealTwo A) x i j=(A x i j).im at D0
    unfold hodgeTwo raiseTwo at D0
    rw [F] at D0
    exact D0
  rw [Complex.mul_re,FR,FI]

theorem kn_actual_phase_pull_preserves_same_sign
    (g F:Cov2) (f:SpaceTimeModel→SpaceTimeModel) (q:ℂ) (x:SpaceTimeModel)
    (hd:(g (f x)).det<0) (hj:0<(actualChartJacobian f x).det) :
    actualCoordinatePull f (knActualChargePhaseOnWrittenField q g F) x=
      knActualChargePhaseOnWrittenField q (actualCoordinatePull f g) (actualCoordinatePull f F) x := by
  let J := actualChartJacobian f x
  have E : knActualChargePhaseOnWrittenField q g F (f x)=q.re • F (f x)-q.im • hodgeTwo g F (f x) := by
    ext i j
    rfl
  have Z : hodgeTwo (actualCoordinatePull f g) (actualCoordinatePull f F) x=
      actualCoordinatePull f (hodgeTwo g F) x := by
    ext i j
    exact actual_coordinate_hodge_pull_pos g F f x hd hj i j
  ext i j
  change (J.transpose*knActualChargePhaseOnWrittenField q g F (f x)*J) i j=
    q.re*(J.transpose*F (f x)*J) i j-q.im*hodgeTwo (actualCoordinatePull f g) (actualCoordinatePull f F) x i j
  rw [E,Z,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul]
  rfl

theorem kn_actual_signed_Q_dyonic_electrovac_on_exterior
    (P:Parameters) (ε Qe Qm:ℝ) (he:ε^2=1) (x:SpaceTimeModel)
    (hx:x∈actualKNPositiveOrientationBox (outer P)) :
    EinsteinMaxwellAt (knOriginalSignedQMetric P ε) (knActualSignedQDyonic P ε Qe Qm) x := by
  let O := actualKNPositiveOrientationBox (outer P)
  let f := originalKNSignedToBL P ε
  let g := actualKNWrittenMetric P
  let F := knOriginalWrittenElectricField P
  let q := physicalKNChargePhase Qe Qm
  let B := knActualChargePhaseOnWrittenField q g F
  let G := knOriginalSignedQMetric P ε
  let V := knOriginalWrittenElectricField P
  have Op := (kn_off_axis_actual_box_open_and_convex (outer P)).1
  have fO := kn_actual_signed_BL_transition_maps_same_exterior P ε
  have Gs (i j:Ix4) : ContDiffOn ℝ ∞ (fun y=>g y i j) O :=
    kn_offshell_actual_written_metric_smooth P i j
  have Fs (i j:Ix4) : ContDiffOn ℝ ∞ (fun y=>F y i j) O := by
    intro y hy
    exact (kn_actual_signed_Q_electric_Faraday_analytic P y
      (kn_offshell_actual_written_exterior_positivity P y hy).1 i j).contDiffAt.contDiffWithinAt
  have N (y:SpaceTimeModel) (hy:y∈O) : (g y).det<0 :=
    (kn_offshell_actual_written_metric_lorentz P y hy).1
  have Bs (i j:Ix4) : ContDiffOn ℝ ∞ (fun y=>B y i j) O := by
    intro y hy
    have m (a b:Ix4) := (Gs a b y hy).contDiffAt (Op.mem_nhds hy)
    have z (a b:Ix4) := (Fs a b y hy).contDiffAt (Op.mem_nhds hy)
    exact (((contDiffAt_const.mul (z i j)).sub
      (contDiffAt_const.mul (converse_actual_hodge_Faraday_smooth g F y m (N y hy) z i j))) :
      ContDiffAt ℝ ∞ (fun y=>B y i j) y).contDiffWithinAt
  have Ba (y:SpaceTimeModel) (_:y∈O) : (B y).transpose= -B y := by
    have H := actual_hodge_chartMatrix_skew g F y
    ext i j
    have H0 := congrArg (fun M:Matrix Ix4 Ix4 ℝ=>M i j) H
    change hodgeTwo g F y j i= -hodgeTwo g F y i j at H0
    change q.re*F y j i-q.im*hodgeTwo g F y j i=
      -(q.re*F y i j-q.im*hodgeTwo g F y i j)
    have A : F y j i= -F y i j := by
      change chartPartial (fun z=>knOriginalWrittenElectricPotential P z i) y j-
        chartPartial (fun z=>knOriginalWrittenElectricPotential P z j) y i= -
        (chartPartial (fun z=>knOriginalWrittenElectricPotential P z j) y i-
          chartPartial (fun z=>knOriginalWrittenElectricPotential P z i) y j)
      ring
    rw [H0,A]
    ring
  have E (y:SpaceTimeModel) (hy:y∈O) : EinsteinMaxwellAt g B y := by
    have H := kn_original_same_metric_dyonic_electrovac_of_pure_model P Qe Qm y hy
      (kn_original_actual_electrovac_for_every_physical_mass P y hy)
    exact (converse_actual_electrovac_rewrites_same_open_overlap _ _ _ _ O Op
      (fun _ _=>rfl) (kn_actual_phase_reads_original_written_charged_pencil P Qe Qm) y hy).1 H
  have K (y:SpaceTimeModel) (hy:y∈O) : 0<(actualChartJacobian f y).det := by
    change 0<(actualChartJacobian (originalKNSignedToBL P ε) y).det
    rw [kn_actual_signed_BL_transition_determinant_one P ε y hy.1]
    norm_num
  have R := actual_EinsteinMaxwell_pull_written_chart g B f O O Op Op
    (kn_actual_signed_BL_transition_smoothOn P ε) fO K Gs Bs
    (kn_offshell_actual_written_metric_symm P) Ba N E x hx
  have G0 : EqOn (actualCoordinatePull f g) G O := fun y hy=>
    kn_actual_signed_Q_metric_is_true_BL_pull P ε he y hy
  have V0 : EqOn (actualCoordinatePull f F) V O := fun y hy=>
    kn_actual_signed_Q_electric_field_is_true_BL_pull P ε y hy
  have F0 : EqOn (actualCoordinatePull f B) (knActualSignedQDyonic P ε Qe Qm) O := by
    intro y hy
    change actualCoordinatePull f (knActualChargePhaseOnWrittenField q g F) y=_
    rw [kn_actual_phase_pull_preserves_same_sign g F f q y (N _ (fO hy)) (K y hy)]
    unfold knActualSignedQDyonic knActualChargePhaseOnWrittenField hodgeTwo raiseTwo
    rw [G0 hy,V0 hy]
  exact (converse_actual_electrovac_rewrites_same_open_overlap _ _ _ _ O Op G0 F0 x hx).1 R

theorem kn_actual_signed_Q_true_dyonic_electrovac_through_root
    (P:Parameters) (ε Qe Qm:ℝ) (he:ε^2=1) (x:SpaceTimeModel) (ρ:ℝ)
    (ρ0:0<ρ) (ρp:ρ<outer P)
    (root:axisRead 1 x=outer P) (S:0<1-(axisRead 2 x)^2) :
    ∀ r∈Ioo (-ρ) ρ,EinsteinMaxwellAt (knOriginalSignedQMetric P ε) (knActualSignedQDyonic P ε Qe Qm)
      (knActualSignedQRootLine x r) :=
  kn_actual_signed_Q_same_dyonic_equations_continue_through_root P ε Qe Qm he x ρ ρ0 ρp root S
    (fun z hz=>kn_actual_signed_Q_dyonic_electrovac_on_exterior P ε Qe Qm he z hz)

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_phase_reads_original_written_charged_pencil
#print axioms EMClassification.KNConverse.kn_actual_phase_pull_preserves_same_sign
#print axioms EMClassification.KNConverse.kn_actual_signed_Q_true_dyonic_electrovac_through_root
