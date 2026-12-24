import integration_tod3.RecoveryActualOriginalAngularEndFluxMatchesSameSphereRead

/-! Any protected compact spatial swept region suffices. This keeps the exact signed endpoint integrals when the original rest-frame linear correction is not close to the identity. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function MeasureTheory Metric ConverseGlue ChartCovariance StationaryRicci MPCenters
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
local notation "E" => SpaceTimeModel

theorem actual_recovery_compact_pole_free_original_clock_homotopy_flux
    {I : Type*} [Finite I] (P : I→SpaceModel) (τ : SpaceModel→ℝ) (W : SpaceModel→SpaceModel)
    (r : ℝ) (K : Set SpaceModel) (ck : IsCompact K) (avoid : K⊆(range P)ᶜ)
    (T : ∀ θ φ,ContDiffAt ℝ ∞ τ (r • angularDirection θ φ))
    (S : ∀ θ φ,ContDiffAt ℝ ∞ W (r • angularDirection θ φ))
    (sw : ∀ θ φ (s : unitInterval),let x := r • angularDirection θ φ
      x+(s:ℝ) • (W x-x)∈K)
    (B : Cov2) (Bs : ∀ i j,ContDiffOn ℝ ∞ (fun z=>B z i j) (actualSingleCoulombSpatialProjection ⁻¹' (range P)ᶜ))
    (alt : ∀ z,actualSingleCoulombSpatialProjection z∉range P→(B z).transpose= -B z)
    (closed : ∀ z,actualSingleCoulombSpatialProjection z∉range P→∀i j k,exteriorDerivative B z i j k=0) :
    let f := actualRecoveryClockVaryingMPHomotopy τ W ∘ actualRecoveryAngularCylinderMap r
    (∫ θ in (0:ℝ)..Real.pi,∫ φ in (0:ℝ)..2*Real.pi,actualCoordinatePull f B (actualAngularParameters θ φ 1) 1 2)=
      (∫ θ in (0:ℝ)..Real.pi,∫ φ in (0:ℝ)..2*Real.pi,actualCoordinatePull f B (actualAngularParameters θ φ 0) 1 2) := by
  intro f
  have track (θ φ : ℝ) (s : unitInterval) : actualSingleCoulombSpatialProjection (f (actualAngularParameters θ φ s))∈K := by
    change actualSingleCoulombSpatialProjection (actualRecoveryClockVaryingMPHomotopy τ W
      (actualRecoveryAngularCylinderMap r (actualAngularParameters θ φ s)))∈K
    rw [actual_recovery_clock_varying_MP_tube_true_position,map_add,map_smul,
      (mp_actual_one_pole_spatial_projection_slots 0).1,smul_zero,zero_add,
      mp_actual_angular_spatial_coordinate_projection_is_original]
    exact sw θ φ s
  obtain ⟨C,Cs,Ca,agree⟩ := actual_recovery_compact_pole_free_shell_has_smooth_spacetime_two_representative K
    (range P)ᶜ ck (finite_range P).isClosed.isOpen_compl avoid B Bs alt
  have R : (∫ θ in (0:ℝ)..Real.pi,∫ φ in (0:ℝ)..2*Real.pi,actualCoordinatePull f C (actualAngularParameters θ φ 1) 1 2)=
      (∫ θ in (0:ℝ)..Real.pi,∫ φ in (0:ℝ)..2*Real.pi,actualCoordinatePull f C (actualAngularParameters θ φ 0) 1 2) := by
    apply actual_recovery_angular_cylinder_stokes_for_actual_smooth_worldtube r _
      (actual_recovery_clock_varying_MP_is_smooth_over_sphere τ W r T S) C Cs Ca 0 1 zero_le_one
    intro θ _ φ _ s hs i j k
    have q := track θ φ ⟨s,hs⟩
    exact (actual_recovery_exterior_derivative_from_same_spacetime_two_germ (agree _ q) i j k).trans (closed _ (avoid q) i j k)
  have ends (s : unitInterval) : (fun θ φ=>actualCoordinatePull f C (actualAngularParameters θ φ s) 1 2)=
      (fun θ φ=>actualCoordinatePull f B (actualAngularParameters θ φ s) 1 2) := by
    funext θ φ
    let z := actualAngularParameters θ φ s
    change ((actualChartJacobian f z).transpose*C (f z)*actualChartJacobian f z) 1 2=
      ((actualChartJacobian f z).transpose*B (f z)*actualChartJacobian f z) 1 2
    rw [(agree _ (track θ φ s)).self_of_nhds]
  exact (congrArg (fun H : ℝ→ℝ→ℝ=>∫ θ in (0:ℝ)..Real.pi,∫ φ in (0:ℝ)..2*Real.pi,H θ φ) (ends 1)).symm.trans
    (R.trans (congrArg (fun H : ℝ→ℝ→ℝ=>∫ θ in (0:ℝ)..Real.pi,∫ φ in (0:ℝ)..2*Real.pi,H θ φ) (ends 0)))

theorem actual_recovery_genuine_original_end_angular_flux_via_any_protected_sweep
    {I : Type*} [Finite I] (P : I→SpaceModel) (τ : SpaceModel→ℝ) (W : SpaceModel→SpaceModel)
    (r : ℝ) (K : Set SpaceModel) (ck : IsCompact K) (avoid : K⊆(range P)ᶜ)
    (T : ∀ θ φ,ContDiffAt ℝ ∞ τ (r • angularDirection θ φ))
    (S : ∀ θ φ,ContDiffAt ℝ ∞ W (r • angularDirection θ φ))
    (sw : ∀ θ φ (s : unitInterval),let x := r • angularDirection θ φ
      x+(s:ℝ) • (W x-x)∈K)
    (B : Cov2) (Bs : ∀ i j,ContDiffOn ℝ ∞ (fun z=>B z i j) (actualSingleCoulombSpatialProjection ⁻¹' (range P)ᶜ))
    (alt : ∀ z,actualSingleCoulombSpatialProjection z∉range P→(B z).transpose= -B z)
    (closed : ∀ z,actualSingleCoulombSpatialProjection z∉range P→∀i j k,exteriorDerivative B z i j k=0)
    (endMap : E→E) (endSmooth : ContDiff ℝ ∞ endMap) (s : ℝ)
    (registered : ∀ θ φ,let x := r • angularDirection θ φ
      endMap (actualAngularParameters θ φ s)=τ x • eAxis 0+actualSphereHomotopySpatialInclusion (W x)) :
    (∫ θ in (0:ℝ)..Real.pi,∫ φ in (0:ℝ)..2*Real.pi,actualCoordinatePull endMap B (actualAngularParameters θ φ s) 1 2)=
      (∫ θ in (0:ℝ)..Real.pi,∫ φ in (0:ℝ)..2*Real.pi,
        actualCoordinatePull (actualSphereHomotopyWrittenMap (fun _=>0) (fun _=>r)) B (actualAngularParameters θ φ 0) 1 2) := by
  let H := actualRecoveryClockVaryingMPHomotopy τ W ∘ actualRecoveryAngularCylinderMap r
  let std := actualSphereHomotopyWrittenMap (fun _=>0) (fun _=>r)
  have hs : ContDiff ℝ ∞ H := contDiff_iff_contDiffAt.mpr fun z=>
    (actual_recovery_clock_varying_MP_is_smooth_over_sphere τ W r T S z).comp z
      (actual_recovery_angular_cylinder_smooth r).contDiffAt
  have st := original_actual_angular_homotopy_is_smooth (fun _=>0) (fun _=>r) contDiff_const contDiff_const
  have start (θ φ : ℝ) : H (actualAngularParameters θ φ 0)=std (actualAngularParameters θ φ 0) := by
    change actualRecoveryClockVaryingMPHomotopy τ W (actualRecoveryAngularCylinderMap r (actualAngularParameters θ φ 0))=_
    rw [actual_recovery_clock_varying_MP_tube_true_position]
    simp [std,actualSphereHomotopyWrittenMap,actualAngularParameters]
  have finish (θ φ : ℝ) : endMap (actualAngularParameters θ φ s)=H (actualAngularParameters θ φ 1) := by
    rw [registered]
    change _=actualRecoveryClockVaryingMPHomotopy τ W (actualRecoveryAngularCylinderMap r (actualAngularParameters θ φ 1))
    rw [actual_recovery_clock_varying_MP_tube_true_position]
    simp
  exact (actual_recovery_equal_original_sphere_parametrizations_keep_true_flux B endMap H endSmooth hs s 1 finish).trans
    ((actual_recovery_compact_pole_free_original_clock_homotopy_flux P τ W r K ck avoid T S sw B Bs alt closed).trans
      (actual_recovery_equal_original_sphere_parametrizations_keep_true_flux B H std hs st 0 0 start))

#print axioms actual_recovery_compact_pole_free_original_clock_homotopy_flux
#print axioms actual_recovery_genuine_original_end_angular_flux_via_any_protected_sweep
end
end EMClassification.Tod3.Recovery
