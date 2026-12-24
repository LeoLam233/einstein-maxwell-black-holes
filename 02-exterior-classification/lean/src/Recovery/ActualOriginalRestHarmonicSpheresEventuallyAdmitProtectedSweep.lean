import integration_tod3.RecoveryActualOriginalRestFrameKeepsFarSphereOutside
import integration_tod3.RecoveryActualPoleFreeWorldtubeReadsOriginalModelFlux

/-! All sufficiently large ORIGINAL raw radii admit one compact pole-free
swept shell, after the very same rest boost, harmonic correction and
normalized developing map. No assumption that the original Cartesian
coordinates are the harmonic ones. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Metric RestHarmonic ConverseGlue
open scoped Topology ContDiff NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem actual_recovery_all_large_original_raw_spheres_have_protected_sweep
    {I : Type*} [Finite I] (P : I→SpaceModel)
    (m : SpaceModel) (u : Ix4→SpaceModel→ℝ) (p : ℝ≥0) (p1 : p<1)
    (L : LipschitzWith p (normOriginalRestHarmonicSpatialDisplacement u))
    (Y : SpaceModel→SpaceModel) (R M : ℝ) (m0 : 0≤M)
    (E : ∀ z,R≤‖z‖→‖Y z-z‖≤M) :
    ∃ S:ℝ,0<S ∧ ∀ r:ℝ,r≥S→∃ K:Set SpaceModel,IsCompact K ∧ K⊆(range P)ᶜ ∧
      ∀ θ φ (s : unitInterval),let x := r • angularDirection θ φ
        x+(s:ℝ) • (Y (restMassActualHarmonicSpatialForwardFromRaw m u x)-x)∈K := by
  let d := ‖normOriginalRestHarmonicSpatialDisplacement u 0‖+M
  obtain ⟨b,hb⟩ := (finite_range (fun i=>‖P i‖)).bddAbove
  let k := 1-(p:ℝ)
  have kp : 0<k := sub_pos.mpr (show (p:ℝ)<1 from p1)
  let A := normOriginalRestSpatialFrame m
  let D := ‖normOriginalRestHarmonicSpatialDisplacement u 0‖
  let S := max 1 ((max (R+D) (b+d+1))/k)
  have s0 : 0<S := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨S,s0,?_⟩
  intro r hr
  have r0 : 0<r := s0.trans_le hr
  have B : max (R+D) (b+d+1)≤k*r := by
    rw [mul_comm]
    exact (div_le_iff₀ kp).mp ((le_max_right _ _).trans hr)
  have big : R≤k*r-D := by linarith only [(le_max_left (R+D) (b+d+1)).trans B]
  have exc : b<k*r-d := by linarith only [(le_max_right (R+D) (b+d+1)).trans B]
  let hi := (2+((p:ℝ)+1)*‖A.toContinuousLinearMap‖)*r+d
  let K := closedBall (0:SpaceModel) hi∩{x : SpaceModel|k*r-d≤‖x‖}
  refine ⟨K,(isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm),?_,?_⟩
  · intro z hz
    rintro ⟨i,hi'⟩
    have low := hz.2
    change k*r-d≤‖z‖ at low
    rw [←hi'] at low
    exact (not_lt_of_ge (hb (mem_range_self i))) (exc.trans_le low)
  · intro θ φ s
    let x := r • angularDirection θ φ
    have rx : ‖x‖=r := by
      change ‖r • angularDirection θ φ‖=r
      rw [norm_smul,Real.norm_of_nonneg r0.le,original_actual_angular_direction_is_unit,mul_one]
    have Q := actual_recovery_original_rest_harmonic_developing_protected_chord m u p p1 L Y R M m0 E
      x (by rw [rx]; exact big) s
    change k*‖x‖-d≤_ ∧ _≤(2+((p:ℝ)+1)*‖A.toContinuousLinearMap‖)*‖x‖+d at Q
    rw [rx] at Q
    exact ⟨mem_closedBall.mpr (by rw [dist_zero_right]; exact Q.2),Q.1⟩

#print axioms actual_recovery_all_large_original_raw_spheres_have_protected_sweep
end
end EMClassification.Tod3.Recovery