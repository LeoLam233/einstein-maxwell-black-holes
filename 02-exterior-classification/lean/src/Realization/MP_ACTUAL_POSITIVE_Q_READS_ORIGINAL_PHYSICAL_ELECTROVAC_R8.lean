import TOD2_REALIZATION_MP_ACTUAL_POSITIVE_Q_CARTESIAN_MAP_TRUE_NONSINGULAR_R5
import TOD2_REALIZATION_MP_ACTUAL_CARTESIAN_EXTERIOR_PHYSICAL_FARADAY_BILINEAR_R5
import TOD2_REALIZATION_MP_ACTUAL_SIGNED_Q_ANALYTIC_EXTENSION_OF_ALL_THREE_EQUATIONS_R7
import TOD2_REALIZATION_ACTUAL_ELECTROVAC_TRUE_NONSINGULAR_LOCAL_CHART_R2
import TOD2_REALIZATION_ACTUAL_WRITTEN_INVERSE_TRANSPORTS_SAME_COVARIANT_FIELDS_R4

/-! Same original Cartesian MP electrovac transported to the
positive side of the genuine new q collar. This provides the
physical (not only formal analytic) side of signed continuation. -/
namespace EMClassification.MPCenters
open Set Function Filter Matrix KNConverse ConverseGlue EMClassification.Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
local notation "E" => SpaceTimeModel
variable {k:ℕ}

theorem mp_actual_positive_q_same_original_Cartesian_both_fields_and_equations
    (P:MPCenters k) (i:Fin k) (ε ρ:ℝ) (eps:ε^2=1)
    (H:∀r:ℝ,∀n:KNUnitDirection,|r|<ρ→
      (∀j:Fin k,j≠i→P.actualMPBlowupPosition i r n.val≠P.center j) ∧
      0<P.mpSignedCollarDenominator i (r,n.val)) :
    let f:=P.mpActualPositiveQCartesianMap i ε
    let V:=(mpActualSignedQPhysicalTailRoom 0 ρ:Set E)
    EqOn (actualCoordinatePull f P.actualMPFullNativeMetric) (P.mpActualSignedQMetric i ε) V ∧
    EqOn (actualCoordinatePull f P.actualMPFullNativeFaraday) (P.mpActualSignedQFaraday i ε) V ∧
    ∀z∈V,EinsteinMaxwellAt (P.mpActualSignedQMetric i ε) (P.mpActualSignedQFaraday i ε) z := by
  intro f V
  let O:=(P.actualMPExteriorOpen:Set E)
  let g:=P.actualMPFullNativeMetric
  let F:=P.actualMPFullNativeFaraday
  let g₀:=P.mpActualSignedQMetric i ε
  let F₀:=P.mpActualSignedQFaraday i ε
  have V₀:IsOpen V:=(mpActualSignedQPhysicalTailRoom 0 ρ).isOpen
  have O₀:IsOpen O:=P.actualMPExteriorOpen.isOpen
  have r (z:E) (Z:z∈V) : axisRead 1 z∈Ioo (0:ℝ) ρ:=Z.1
  have q (z:E) (Z:z∈V) : axisRead 2 z∈Ioo (-1:ℝ) 1:=Z.2
  let p:=fun z:E=>(mpActualSignedQPoint z).2
  have N (z:E) (Z:z∈V):spatialDot (p z) (p z)=1:=
    (kn_original_positive_latitude_radius_and_unit (axisRead 2 z) (axisRead 3 z) (q z Z)).2.2
  let n:=fun (z:E) (Z:z∈V)=> (⟨p z,N z Z⟩:KNUnitDirection)
  have width (z:E) (Z:z∈V) : |axisRead 1 z|<ρ:=by rw [abs_of_pos (r z Z).1];exact (r z Z).2
  have A (z:E) (Z:z∈V) : P.mpSignedCollarDenominator i (mpActualSignedQPoint z)≠0 :=
    (H (axisRead 1 z) (n z Z) (width z Z)).2.ne'
  have S (z:E) (Z:z∈V) (j:Fin k) : P.actualMPBlowupPosition i (axisRead 1 z) (p z)≠P.center j := by
    by_cases J:j=i
    · subst j
      exact P.actual_mp_physical_positive_radius_away_from_its_own_center i (axisRead 1 z) (r z Z).1 (n z Z)
    · exact (H (axisRead 1 z) (n z Z) (width z Z)).1 j J
  have Sf (z:E) : normMPNativeSpatialProjection (f z)=P.actualMPBlowupPosition i (axisRead 1 z) (p z) := by
    unfold f mpActualPositiveQCartesianMap
    rw [mp_actual_cartesian_assembly_CLM_exact]
    exact (actual_mp_assemble_cartesian_reads_both_true_coordinates _).2
  have map : MapsTo f V O := by
    intro z Z
    change normMPNativeSpatialProjection (f z)∉range P.center
    rw [Sf]
    rintro ⟨j,h⟩
    exact S z Z j h.symm
  have sf (z:E) (Z:z∈V):ContDiffAt ℝ ∞ f z:=
    P.mp_actual_positive_Q_written_cartesian_smooth i ε z (r z Z).1 (q z Z)
  have compare (z:E) (Z:z∈V) : actualCoordinatePull f g z=g₀ z∧actualCoordinatePull f F z=F₀ z := by
    let x:P.actualMPExteriorOpen:=⟨f z,map Z⟩
    let y:P.Exterior:=⟨P.actualMPBlowupPosition i (axisRead 1 z) (p z),S z Z⟩
    have same : (⟨normMPNativeSpatialProjection x.val,P.actual_mp_exterior_in_original_spatial_model x⟩:P.Exterior)=y :=
      Subtype.ext (Sf z)
    have D := (sf z Z).differentiableAt (by simp)
    let J:=fderiv ℝ f z
    let W:=fun a:Ix4=>mpActualSignedQColumn z (eAxis a)
    let w:=fun a:Ix4=>P.mpActualPhysicalSingularClockShiftVelocity i ε (axisRead 1 z) (p z) (W a)
    have read (a:Ix4) :
        (axisRead 0 (J (eAxis a)),normMPNativeSpatialProjection (J (eAxis a)))=w a := by
      have HJ : J (eAxis a)=actualMPAssembleCartesian (w a) :=
        P.mp_actual_positive_Q_written_cartesian_has_exact_shift_columns i ε z (eAxis a) (r z Z).1 (q z Z)
      rw [HJ]
      exact Prod.ext (actual_mp_assemble_cartesian_reads_both_true_coordinates (w a)).1
        (actual_mp_assemble_cartesian_reads_both_true_coordinates (w a)).2
    have tan (a:Ix4):spatialDot (p z) (W a).2=0:=
      mp_actual_kn_positive_latitude_column_is_tangent_to_its_true_sphere _ _ _ _ (q z Z)
    constructor <;> ext a b
    · have samePull := actual_coordinate_pull_reads_same_true_bilinear f g z D (eAxis a) (eAxis b)
      rw [chartB_axes] at samePull
      have G:=P.actual_mp_manifold_ext_metric_bilinear x (J (eAxis a)) (J (eAxis b))
      change chartB g (f z) (J (eAxis a)) (J (eAxis b))=_ at G
      rw [same,read,read] at G
      exact samePull.trans (G.trans ((P.mp_actual_signed_whole_metric_exactly_is_original_positive_collar_pull
        i ε (axisRead 0 x.val) (axisRead 1 z) (p z) (W a) (W b) eps (r z Z).1
        (N z Z) (tan a) (tan b) (S z Z) (A z Z)).trans
        (P.mp_actual_signed_Q_metric_reads_same_native_tangent_rows i ε z a b (q z Z))))
    · have samePull := actual_coordinate_pull_reads_same_true_bilinear f F z D (eAxis a) (eAxis b)
      rw [chartB_axes] at samePull
      have G:=P.actual_mp_cartesian_original_Faraday_bilinear x (J (eAxis a)) (J (eAxis b))
      rw [same,read,read] at G
      exact samePull.trans (G.trans (P.mp_actual_signed_Faraday_is_exact_same_original_exterior_pull
        i ε (axisRead 1 z) (p z) (W a) (W b) (r z Z).1 (N z Z) (tan a) (tan b) (S z Z) (A z Z)))
  have gEq : EqOn (actualCoordinatePull f g) g₀ V:=fun z Z=>(compare z Z).1
  have fEq : EqOn (actualCoordinatePull f F) F₀ V:=fun z Z=>(compare z Z).2
  obtain ⟨GS,FS,M,N₀,Dt,Eq⟩:=P.actual_mp_cartesian_true_exterior_electrovac_flags
  refine ⟨gEq,fEq,fun z Z=>?_⟩
  have J := actual_injective_true_derivative_has_nonzero_coordinate_Jacobian f z
    ((sf z Z).differentiableAt (by simp))
    (P.mp_actual_positive_Q_cartesian_linear_derivative_injective i ε z (r z Z).1 (q z Z))
  have eqPull := actual_EinsteinMaxwell_pull_from_nonsingular_true_local_chart g F f V O V₀ O₀
    (fun z Z=>(sf z Z).contDiffWithinAt) map GS FS M N₀ Dt Eq z Z J
  exact (converse_actual_electrovac_rewrites_same_open_overlap _ _ g₀ F₀ V V₀ gEq fEq z Z).1 eqPull

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_positive_q_same_original_Cartesian_both_fields_and_equations
