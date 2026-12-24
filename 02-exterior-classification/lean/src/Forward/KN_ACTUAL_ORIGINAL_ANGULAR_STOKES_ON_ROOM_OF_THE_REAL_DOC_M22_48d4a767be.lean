import integration_tod3.RecoveryActualPoleFreeWorldtubeReadsOriginalModelFlux

/-! A KN radial chart excludes a whole ball, not only finitely many points.
All Stokes comparisons below use the 2-form solely on a compact swept
room in its actual exterior. G may include an arbitrary ambient rotation,
the original clock, the raw/harmonic shear, or a smooth radial sweep. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function MeasureTheory Metric ConverseGlue ChartCovariance StationaryRicci MPCenters
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
local notation "E" => SpaceTimeModel

theorem kn_actual_original_clock_sphere_worldtube_in_any_open_native_exterior_preserves_its_physical_flux
    (Ω K:Set SpaceModel) (o:IsOpen Ω) (ck:IsCompact K) (sub:K⊆Ω)
    (r:ℝ) (G:E→E) (Gs:∀z,ContDiffAt ℝ ∞ G (actualRecoveryAngularCylinderMap r z))
    (sw:∀θ φ (s:unitInterval),actualSingleCoulombSpatialProjection
      (G (actualRecoveryAngularCylinderMap r (actualAngularParameters θ φ s)))∈K)
    (B:Cov2) (Bs:∀i j,ContDiffOn ℝ ∞ (fun z=>B z i j) (actualSingleCoulombSpatialProjection ⁻¹' Ω))
    (alt:∀z,actualSingleCoulombSpatialProjection z∈Ω→(B z).transpose= -B z)
    (closed:∀z,actualSingleCoulombSpatialProjection z∈Ω→∀i j k,exteriorDerivative B z i j k=0) :
    let f:=G ∘ actualRecoveryAngularCylinderMap r
    (∫θ in (0:ℝ)..Real.pi,∫φ in (0:ℝ)..2*Real.pi,actualCoordinatePull f B (actualAngularParameters θ φ 1) 1 2)=
      ∫θ in (0:ℝ)..Real.pi,∫φ in (0:ℝ)..2*Real.pi,actualCoordinatePull f B (actualAngularParameters θ φ 0) 1 2 := by
  intro f
  obtain ⟨C,Cs,Ca,agree⟩:=actual_recovery_compact_pole_free_shell_has_smooth_spacetime_two_representative K Ω ck o sub B Bs alt
  have R:(∫θ in (0:ℝ)..Real.pi,∫φ in (0:ℝ)..2*Real.pi,actualCoordinatePull f C (actualAngularParameters θ φ 1) 1 2)=
      ∫θ in (0:ℝ)..Real.pi,∫φ in (0:ℝ)..2*Real.pi,actualCoordinatePull f C (actualAngularParameters θ φ 0) 1 2:=by
    apply actual_recovery_angular_cylinder_stokes_for_actual_smooth_worldtube r G Gs C Cs Ca 0 1 zero_le_one
    intro θ _ φ _ s hs i j k
    have q:=sw θ φ ⟨s,hs⟩
    exact (actual_recovery_exterior_derivative_from_same_spacetime_two_germ (agree _ q) i j k).trans (closed _ (sub q) i j k)
  have ends (s:unitInterval):(fun θ φ=>actualCoordinatePull f C (actualAngularParameters θ φ s) 1 2)=
      (fun θ φ=>actualCoordinatePull f B (actualAngularParameters θ φ s) 1 2):=by
    funext θ φ
    let z:=actualAngularParameters θ φ s
    change ((actualChartJacobian f z).transpose*C (f z)*actualChartJacobian f z) 1 2=
      ((actualChartJacobian f z).transpose*B (f z)*actualChartJacobian f z) 1 2
    have e:C (f z)=B (f z):=(agree _ (sw θ φ s)).self_of_nhds
    rw [e]
  exact (congrArg (fun H:ℝ→ℝ→ℝ=>∫θ in (0:ℝ)..Real.pi,∫φ in (0:ℝ)..2*Real.pi,H θ φ) (ends 1)).symm.trans
    (R.trans (congrArg (fun H:ℝ→ℝ→ℝ=>∫θ in (0:ℝ)..Real.pi,∫φ in (0:ℝ)..2*Real.pi,H θ φ) (ends 0)))

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_original_clock_sphere_worldtube_in_any_open_native_exterior_preserves_its_physical_flux
