import integration_tod3.StationaryActualLocalPhysicalOutput
import integration_tod3.RecoveryActualSZeroOriginalMetricSlots
import integration_tod3.RecoveryActualTrueProductOrientedNormalFrame

/-! Simultaneous self-duality, original field equations and stationary
potential reads at the prescribed, actual §9 primitive, rather than a
primitive picked independently by the local Poincaré solve. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 StationaryTransform StationaryRicci
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

theorem actual_recovery_prescribed_zero_angle_rotation_has_both_complex_duals
    (Ω : Set SpaceTimeModel) (g : Cov2) (E Φ : SpaceTimeModel→ℂ) (F H : SpaceTimeModel→Two)
    (P : ActualOriginalRotationChart Ω g E Φ F H) (w : SpaceTimeModel→V4)
    (wSmooth : ∀ i,ContDiffOn ℝ ∞ (fun y=>w y i) Ω)
    (wTime : ∀ y∈Ω,w y 0=1-registeredAngleD (originalU E) (Real.pi/2) y)
    (wCurl : ∀ y∈Ω,dOne (dChartOne (fun z=>realToComplexSlot (w z)) y)=
      registeredPrimitiveTheta (originalU E) H 0 y)
    (z : SpaceTimeModel) (hz : z∈Ω) (un : originalU E z≠0) :
    let t := Real.pi/2
    let U := originalU E
    let W := fun _ : ℝ=>w
    let G := registeredAngleMetric g U W t
    let A := registeredAngleFirst U Φ F H W t
    let B := registeredAngleSecond U H W t
    ActualRotationAt g E Φ F H W t z ∧ IsWrittenSelfDual G A z ∧ IsWrittenSelfDual G B z ∧
      skew (A z) ∧ skew (B z) := by
  intro t U W G A B
  have cs : Real.cos t=0 := Real.cos_pi_div_two
  have reg : chiAngle (U z) t≠0 := (KNConverse.kn_sZero_actual_angle_uses_U (U z)).symm ▸ un
  have n : Real.cos t≠1 := by rw [cs]; norm_num
  obtain ⟨W₀⟩ := actual_create_canonical_primitive Ω g E H P.ernst
  have nt (y : SpaceTimeModel) (hy : y∈Ω) : w y 0=1-(registeredAngleDenPoly U).eval y (Real.cos t) := by
    rw [actual_registered_den_poly_eval]
    exact wTime y hy
  have ct (y : SpaceTimeModel) (hy : y∈Ω) : dOne (dChartOne (fun z=>realToComplexSlot (w z)) y)=
      registeredPrimitiveTheta U H (Real.cos t) y := cs.symm ▸ wCurl y hy
  obtain ⟨C,matchW⟩ := actual_fit_prescribed_theta_primitive Ω U H P.ernst.isOpen
    P.ernst.convex W₀ (Real.cos t) n w wSmooth nt ct
  have eq : C.angle t=w := matchW
  have eg : registeredAngleMetric g U C.angle t=G := by
    change transformedPhysicalMetric _ (C.angle t) _ g=transformedPhysicalMetric _ w _ g
    rw [eq]
  have ea : registeredAngleFirst U Φ F H C.angle t=A := by
    unfold A registeredAngleFirst
    rw [eq]
  have eb : registeredAngleSecond U H C.angle t=B := by
    unfold B registeredAngleSecond
    rw [eq]
  have M := actual_canonical_Maxwell_read_at Ω g E Φ F H P C t z hz reg
  have d₁ : IsWrittenSelfDual G A z := eg ▸ ea ▸ M.1.2.2.1
  have d₂ : IsWrittenSelfDual G B z := eg ▸ eb ▸ M.2.2.2.1
  have sk := actual_registered_angle_alternating U Φ F H W t z (P.Fskew z hz) (P.ernst.Hskew z hz)
  exact ⟨actualRotationAt_transfer_primitive g E Φ F H C.angle W t z eq
    (actual_canonical_rotation_on_written_chart Ω g E Φ F H P C t z hz reg),d₁,d₂,sk⟩

theorem actual_recovery_selfdual_real_zero_forces_entire_original_complex_field_zero
    (G : Cov2) (F : SpaceTimeModel→Two) (x : SpaceTimeModel)
    (d : IsWrittenSelfDual G F x) (re : readRealTwo F x=0) : F x=0 := by
  have h := actual_writtenHodge_as_physicalPoint G F x d.1
  have r : complexReMatrix (F x)=0 := re
  rw [r] at h
  have zero : physicalPointDual (G x) 0 1=0 := by
    ext i j
    simp [physicalPointDual,signedHodgeMatrix]
  rw [zero] at h
  funext i j
  exact Complex.ext (congrFun (congrFun re i) j) ((congrFun (congrFun h i) j).symm)

#print axioms actual_recovery_prescribed_zero_angle_rotation_has_both_complex_duals
#print axioms actual_recovery_selfdual_real_zero_forces_entire_original_complex_field_zero
end
end EMClassification.Tod3.Recovery
