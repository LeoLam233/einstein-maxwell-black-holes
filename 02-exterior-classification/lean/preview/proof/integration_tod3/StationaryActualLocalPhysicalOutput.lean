import integration_tod3.StationaryActualCanonicalEinstein
import integration_tod3.StationaryActualPrescribedPrimitive

/-! The two true Einstein–Maxwell fields of the C30R local
stationary action, including their complex stationary potentials. -/
namespace EMClassification.Tod3.StationaryTransform
open Set Filter StationaryRicci Tod4
open scoped Topology ContDiff
noncomputable section

def ActualTwoFieldEinsteinMaxwellAt
    (g : Cov2) (P Q : SpaceTimeModel→Two) (x : SpaceTimeModel) : Prop :=
  (g x).det<0 ∧
    (∀ i j,ricci g x i j=2*(emStress g (readRealTwo P) x i j+emStress g (readRealTwo Q) x i j)) ∧
    (∀ i j k,exteriorDerivative (readRealTwo P) x i j k=0) ∧
    (∀ i j k,exteriorDerivative (hodgeTwo g (readRealTwo P)) x i j k=0) ∧
    (∀ i j k,exteriorDerivative (readRealTwo Q) x i j k=0) ∧
    (∀ i j k,exteriorDerivative (hodgeTwo g (readRealTwo Q)) x i j k=0)

theorem actual_readReal_Maxwell_from_dual_closed (g : Cov2) (P : SpaceTimeModel→Two)
    (x : SpaceTimeModel) (reg : ∀ i j,DifferentiableAt ℝ (fun y=>P y i j) x)
    (closed : dTwo (dChartTwo P x)=0) (dual : ∀ᶠ y in 𝓝 x,IsWrittenSelfDual g P y) :
    (∀ i j k,exteriorDerivative (readRealTwo P) x i j k=0) ∧
      ∀ i j k,exteriorDerivative (hodgeTwo g (readRealTwo P)) x i j k=0 := by
  obtain ⟨r,q⟩ := actual_complex_closed_gives_real_pair P x reg closed
  have hd (d i j : Ix) : chartPartial (fun y=>hodgeTwo g (readRealTwo P) y i j) x d=
      chartPartial (fun y=>readImagTwo P y i j) x d := by
    have e : (fun y=>hodgeTwo g (readRealTwo P) y i j)=ᶠ[𝓝 x] (fun y=>readImagTwo P y i j) :=
      dual.mono (fun y h=>congrArg (fun M : R4=>M i j) h.1)
    unfold chartPartial
    rw [e.fderiv_eq]
  exact ⟨r,fun i j k=>by simpa only [exteriorDerivative,hd] using q i j k⟩

def ActualRotationAt (g : Cov2) (E Φ : SpaceTimeModel→ℂ) (F H : SpaceTimeModel→Two)
    (w : ℝ→SpaceTimeModel→V4) (t : ℝ) (x : SpaceTimeModel) : Prop :=
  let U := originalU E
  let χ := fun y=>chiAngle (U y) t
  let V₂ := manuscriptV₂ E (sinAngle t)
  let p := registeredAngleMetric g U w t
  let P₁ := registeredAngleFirst U Φ F H w t
  let P₂ := registeredAngleSecond U H w t
  ActualTwoFieldEinsteinMaxwellAt p P₁ P₂ x ∧
    iTwo (realToComplexSlot stationTime) (P₁ x)=chartPotentialOne (fun y=>Φ y/χ y) x ∧
    iTwo (realToComplexSlot stationTime) (P₂ x)=chartPotentialOne (fun y=>V₂ y/χ y) x

theorem actual_canonical_rotation_on_written_chart
    (Ω : Set SpaceTimeModel) (g : Cov2) (E Φ : SpaceTimeModel→ℂ) (F H : SpaceTimeModel→Two)
    (P : ActualOriginalRotationChart Ω g E Φ F H) (W : CanonicalRotationPrimitive Ω (originalU E) H)
    (t : ℝ) (x : SpaceTimeModel) (hx : x∈Ω) (hχ : chiAngle (originalU E x) t≠0) :
    ActualRotationAt g E Φ F H W.angle t x := by
  let U := originalU E
  let p := registeredAngleMetric g U W.angle t
  let P₁ := registeredAngleFirst U Φ F H W.angle t
  let P₂ := registeredAngleSecond U H W.angle t
  have uD := ((actual_originalU_smooth_on Ω E P.ernst.ernstSmooth) x hx).contDiffAt (P.ernst.isOpen.mem_nhds hx)
  have xΩ : ∀ᶠ y in 𝓝 x,y∈Ω := P.ernst.isOpen.mem_nhds hx
  have e : ∀ᶠ y in 𝓝 x,y∈Ω ∧ chiAngle (U y) t≠0 := xΩ.and
    ((actual_chi_angle_contDiffAt U t x ∞ uD).continuousAt.eventually
      (isOpen_compl_singleton.mem_nhds hχ))
  have fields (y : SpaceTimeModel) (hy : y∈Ω) (c : chiAngle (U y) t≠0) :=
    actual_canonical_Maxwell_read_at Ω g E Φ F H P W t y hy c
  have m₁ := actual_readReal_Maxwell_from_dual_closed p P₁ x (fields x hx hχ).1.1 (fields x hx hχ).1.2.1
    (e.mono (fun y hy=>(fields y hy.1 hy.2).1.2.2.1))
  have m₂ := actual_readReal_Maxwell_from_dual_closed p P₂ x (fields x hx hχ).2.1 (fields x hx hχ).2.2.1
    (e.mono (fun y hy=>(fields y hy.1 hy.2).2.2.2.1))
  exact ⟨⟨(actual_canonical_rotation_frame Ω g E Φ F H P W t x hx hχ).1,
    actual_canonical_rotation_Einstein Ω g E Φ F H P W t x hx hχ,m₁.1,m₁.2,m₂.1,m₂.2⟩,
    (fields x hx hχ).1.2.2.2,(fields x hx hχ).2.2.2.2⟩

theorem actualRotationAt_transfer_primitive (g : Cov2) (E Φ : SpaceTimeModel→ℂ)
    (F H : SpaceTimeModel→Two) (w z : ℝ→SpaceTimeModel→V4) (t : ℝ) (x : SpaceTimeModel)
    (eq : w t=z t) (h : ActualRotationAt g E Φ F H w t x) :
    ActualRotationAt g E Φ F H z t x := by
  let U := originalU E
  have eg : registeredAngleMetric g U w t=registeredAngleMetric g U z t := by
    unfold registeredAngleMetric
    rw [eq]
  have e₁ : registeredAngleFirst U Φ F H w t=registeredAngleFirst U Φ F H z t := by
    unfold registeredAngleFirst
    rw [eq]
  have e₂ : registeredAngleSecond U H w t=registeredAngleSecond U H z t := by
    unfold registeredAngleSecond
    rw [eq]
  unfold ActualRotationAt at h ⊢
  dsimp only at h ⊢
  have eg' : registeredAngleMetric g (originalU E) w t=registeredAngleMetric g (originalU E) z t := eg
  have e₁' : registeredAngleFirst (originalU E) Φ F H w t=registeredAngleFirst (originalU E) Φ F H z t := e₁
  have e₂' : registeredAngleSecond (originalU E) H w t=registeredAngleSecond (originalU E) H z t := e₂
  rw [eg',e₁',e₂'] at h
  exact h

set_option maxHeartbeats 900000 in
theorem actual_rotation_for_prescribed_nonunit_parameter
    (Ω : Set SpaceTimeModel) (g : Cov2) (E Φ : SpaceTimeModel→ℂ) (F H : SpaceTimeModel→Two)
    (P : ActualOriginalRotationChart Ω g E Φ F H) (w : SpaceTimeModel→V4) (t : ℝ)
    (ht : Real.cos t≠1)
    (wSmooth : ∀ i,ContDiffOn ℝ ∞ (fun y=>w y i) Ω)
    (wTime : ∀ y∈Ω,w y 0=1-registeredAngleD (originalU E) t y)
    (wCurl : ∀ y∈Ω,dOne (dChartOne (fun z=>realToComplexSlot (w z)) y)=
      registeredPrimitiveTheta (originalU E) H (Real.cos t) y)
    (x : SpaceTimeModel) (hx : x∈Ω) (hχ : chiAngle (originalU E x) t≠0) :
    ActualRotationAt g E Φ F H (fun _=>w) t x := by
  obtain ⟨W⟩ := actual_create_canonical_primitive Ω g E H P.ernst
  have N (y : SpaceTimeModel) (hy : y∈Ω) : w y 0=1-(registeredAngleDenPoly (originalU E)).eval y (Real.cos t) := by
    rw [actual_registered_den_poly_eval]
    exact wTime y hy
  obtain ⟨M,hM⟩ := actual_fit_prescribed_theta_primitive Ω (originalU E) H P.ernst.isOpen
    P.ernst.convex W (Real.cos t) ht w wSmooth N wCurl
  have e : M.angle t=w := hM
  have fields := actual_canonical_rotation_on_written_chart Ω g E Φ F H P M t x hx hχ
  exact actualRotationAt_transfer_primitive g E Φ F H M.angle (fun _=>w) t x e fields

#print axioms actual_readReal_Maxwell_from_dual_closed
#print axioms actual_canonical_rotation_on_written_chart
#print axioms actual_rotation_for_prescribed_nonunit_parameter
end
end EMClassification.Tod3.StationaryTransform

