import integration_tod3.StationaryActualUnitEndpoint
import integration_tod3.StationaryActualPrescribedStationary

/-! C30R Proposition localaction for its full written parameter
range 0≤s≤1 and an arbitrary normalized true local primitive.
The choice θ=acos(s) has exactly the manuscript's a≥0. -/
namespace EMClassification.Tod3.StationaryTransform
open Set Filter StationaryRicci Tod4
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actual_classification_c30r_local_action
    (Ω : Set SpaceTimeModel) (g : Cov2) (E Φ : SpaceTimeModel→ℂ) (F H : SpaceTimeModel→Two)
    (P : ActualOriginalRotationChart Ω g E Φ F H)
    (phS : translationInvariantOn (eAxis 0) Φ Ω)
    (FS : ∀ i j,translationInvariantOn (eAxis 0) (fun y=>F y i j) Ω)
    (s : ℝ) (s0 : 0≤s) (s1 : s≤1) (w : SpaceTimeModel→V4)
    (wS : ∀ i,ContDiffOn ℝ ∞ (fun y=>w y i) Ω)
    (wT : ∀ y∈Ω,w y 0=1-(registeredAngleDenPoly (originalU E)).eval y s)
    (wCurl : ∀ y∈Ω,dOne (dChartOne (fun z=>realToComplexSlot (w z)) y)=
      registeredPrimitiveTheta (originalU E) H s y) :
    let t := Real.arccos s
    let U := originalU E
    let g' := registeredAngleMetric g U (fun _=>w) t
    let P₁ := registeredAngleFirst U Φ F H (fun _=>w) t
    let P₂ := registeredAngleSecond U H (fun _=>w) t
    Real.cos t=s ∧ Real.sin t=Real.sqrt (1-s^2) ∧
    (∀ i j,translationInvariantOn (eAxis 0) (fun y=>g' y i j) Ω) ∧
    (∀ i j,translationInvariantOn (eAxis 0) (fun y=>P₁ y i j) Ω) ∧
    (∀ i j,translationInvariantOn (eAxis 0) (fun y=>P₂ y i j) Ω) ∧
    (∀ x∈Ω,registeredChiParameter U x s≠0 →
      (∃ J : R4,IsUnit J.det ∧ g' x=J.transpose*ηLorentzFour*J) ∧
      ActualRotationAt g E Φ F H (fun _=>w) t x) := by
  let t := Real.arccos s
  let U := originalU E
  let D := registeredAngleD U t
  let g' := registeredAngleMetric g U (fun _=>w) t
  have c : Real.cos t=s := Real.cos_arccos (by linarith) s1
  have a : Real.sin t=Real.sqrt (1-s^2) := by
    have r : (Real.sin t)^2=1-s^2 := by
      have h := Real.sin_sq_add_cos_sq t
      rw [c] at h
      linarith
    rw [←r,Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _))]
  have wt (y : SpaceTimeModel) (hy : y∈Ω) : w y 0=1-D y := by
    have e := wT y hy
    rw [←c,actual_registered_den_poly_eval] at e
    exact e
  have wd (y : SpaceTimeModel) (hy : y∈Ω) :
      dOne (dChartOne (fun z=>realToComplexSlot (w z)) y)=registeredPrimitiveTheta U H (Real.cos t) y := by
    rw [c]
    exact wCurl y hy
  obtain ⟨gs,fs,hs⟩ := actual_received_rotation_slots_stationary Ω g E Φ F H P t w wS wt wd phS FS
  refine ⟨c,a,gs,fs,hs,fun x hx nz=>?_⟩
  have nχ : chiAngle (U x) t≠0 := by
    change denominator (U x) (Real.cos t:ℂ)≠0
    rw [c]
    exact nz
  have positive : 0<D x := Complex.normSq_pos.mpr nχ
  obtain ⟨J,hJ,hG⟩ := P.ernst.frame x hx
  have normal : (∑ i,stationTime i*w x i)=1-D x := by
    simpa [stationTime,ite_mul] using wt x hx
  let J' := (Real.sqrt (D x) • J)*actualRankA stationTime (w x) (D x)
  have data := actual_registered_rank_Lorentz_frame (g x) J stationTime (w x) (D x) hJ hG positive normal
  refine ⟨⟨J',data.1,data.2⟩,?_⟩
  by_cases Q : s=1
  · have t0 : t=0 := by unfold t; rw [Q,Real.arccos_one]
    have v0 (y : SpaceTimeModel) (hy : y∈Ω) : w y 0=0 := by
      have f := wt y hy
      change w y 0=1-Complex.normSq (chiAngle (U y) t) at f
      rw [t0,(actual_angle_zero_coefficients (U y) 0 0 0).1,Complex.normSq_one,sub_self] at f
      exact f
    have vC (y : SpaceTimeModel) (hy : y∈Ω) :
        dOne (dChartOne (fun z=>realToComplexSlot (w z)) y)=0 := by
      rw [wCurl y hy,Q]
      funext i j
      simp [registeredPrimitiveTheta,thetaForm,scaleForm]
    change ActualRotationAt g E Φ F H (fun _=>w) t x
    rw [t0]
    exact actual_rotation_for_unit_basic_primitive Ω g E Φ F H P w wS v0 vC x hx
  · exact actual_rotation_for_prescribed_nonunit_parameter Ω g E Φ F H P w t
      (by rw [c]; exact Q) wS wt wd x hx nχ

#print axioms actual_classification_c30r_local_action
end
end EMClassification.Tod3.StationaryTransform

