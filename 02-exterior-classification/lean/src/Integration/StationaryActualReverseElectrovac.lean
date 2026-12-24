import integration_tod3.StationaryActualOffShellContinuation
import integration_tod3.StationaryActualPrescribedPrimitive

/-! The C30R inverse direction at a prescribed regular nonunit
parameter: genuine electrovac in the transformed chart implies the
original written Einstein equation, with its actual single Maxwell
tensor. This does not use an original Einstein assumption. -/
namespace EMClassification.Tod3.StationaryTransform
open Set Filter StationaryRicci Tod4
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actual_off_shell_canonical_residual_reads_real_fields
    (Ω : Set SpaceTimeModel) (g : Cov2) (E Φ : SpaceTimeModel→ℂ) (F H : SpaceTimeModel→Two)
    (P : ActualOffShellRotationChart Ω g E Φ F H)
    (W : CanonicalRotationPrimitive Ω (originalU E) H)
    (t : ℝ) (x : SpaceTimeModel) (hx : x∈Ω) (hχ : chiAngle (originalU E x) t≠0) :
    let U := originalU E
    let p := registeredAngleMetric g U W.angle t
    let P₁ := registeredAngleFirst U Φ F H W.angle t
    let P₂ := registeredAngleSecond U H W.angle t
    trueWrittenAngleResidual (registeredAngleMetric g U W.angle)
      (fun a=>registeredAngleFirst U Φ F H W.angle a x)
      (fun a=>registeredAngleSecond U H W.angle a x) x t=
    Matrix.of (fun i j=>ricci p x i j-2*(emStress p (readRealTwo P₁) x i j+
      emStress p (readRealTwo P₂) x i j)) := by
  let U := originalU E
  let p := registeredAngleMetric g U W.angle t
  let P₁ := registeredAngleFirst U Φ F H W.angle t
  let P₂ := registeredAngleSecond U H W.angle t
  obtain ⟨neg,J,hJ,hMet⟩ := actual_off_shell_canonical_rotation_frame Ω g E Φ F H P W t x hx hχ
  have fields := actual_off_shell_canonical_Maxwell_read_at Ω g E Φ F H P W t x hx hχ
  have sk := actual_registered_angle_alternating U Φ F H W.angle t x (P.Fskew x hx) (P.ernst.Hskew x hx)
  ext i j
  change ricci p x i j-actualTwoFieldSource (p x)⁻¹ (P₁ x) (P₂ x) i j=
    ricci p x i j-2*(emStress p (readRealTwo P₁) x i j+emStress p (readRealTwo P₂) x i j)
  rw [actual_twoFieldSource_same_physical p P₁ P₂ x J hJ hMet (isUnit_iff_ne_zero.mpr neg.ne)
    sk.1 sk.2 fields.1.2.2.1 fields.2.2.2.1 i j]

theorem actual_off_shell_canonical_Einstein_recovers_original
    (Ω : Set SpaceTimeModel) (g : Cov2) (E Φ : SpaceTimeModel→ℂ) (F H : SpaceTimeModel→Two)
    (P : ActualOffShellRotationChart Ω g E Φ F H) (W : CanonicalRotationPrimitive Ω (originalU E) H)
    (t : ℝ) (x : SpaceTimeModel) (hx : x∈Ω) (hχ : chiAngle (originalU E x) t≠0)
    (known : let U := originalU E
      let p := registeredAngleMetric g U W.angle t
      let P₁ := registeredAngleFirst U Φ F H W.angle t
      let P₂ := registeredAngleSecond U H W.angle t
      ∀ i j,ricci p x i j=2*(emStress p (readRealTwo P₁) x i j+emStress p (readRealTwo P₂) x i j)) :
    ∀ i j,ricci g x i j=2*emStress g (readRealTwo F) x i j := by
  have once := actual_off_shell_canonical_residual_reads_real_fields Ω g E Φ F H P W t x hx hχ
  have Rzero : trueWrittenAngleResidual (registeredAngleMetric g (originalU E) W.angle)
      (fun a=>registeredAngleFirst (originalU E) Φ F H W.angle a x)
      (fun a=>registeredAngleSecond (originalU E) H W.angle a x) x t=0 := by
    rw [once]
    ext i j
    exact sub_eq_zero.mpr (known i j)
  have χ0 : chiAngle (originalU E x) 0≠0 := by
    rw [(actual_angle_zero_coefficients (originalU E x) 0 0 0).1]
    exact one_ne_zero
  have Z := actual_off_shell_residual_zero_from_any_regular_angle Ω g E Φ F H P W x hx t 0 hχ χ0 Rzero
  have G : ∀ᶠ y in 𝓝 x,W.angle 0 y=0 := ((P.ernst.isOpen).eventually_mem hx).mono
    (fun y hy=>(actual_canonical_primitive_reads Ω (originalU E) H P.ernst.isOpen W y hy).2.1)
  obtain ⟨J,hJ,hMet⟩ := P.ernst.frame x hx
  rw [actual_off_shell_angle_zero_reads_original g (originalU E) Φ F H W.angle x G J 1 (Or.inl rfl)
    hJ hMet (isUnit_iff_ne_zero.mpr (P.gNeg x hx).ne) (P.Fskew x hx)
    (actual_writtenHodge_as_physicalPoint g F x (P.Fdual x hx).1)] at Z
  intro i j
  exact sub_eq_zero.mp (congrArg (fun M : R4=>M i j) Z)

theorem actual_off_shell_prescribed_Einstein_recovers_original
    (Ω : Set SpaceTimeModel) (g : Cov2) (E Φ : SpaceTimeModel→ℂ) (F H : SpaceTimeModel→Two)
    (P : ActualOffShellRotationChart Ω g E Φ F H) (w : SpaceTimeModel→V4) (t : ℝ)
    (ht : Real.cos t≠1)
    (wSmooth : ∀ i,ContDiffOn ℝ ∞ (fun y=>w y i) Ω)
    (wTime : ∀ y∈Ω,w y 0=1-registeredAngleD (originalU E) t y)
    (wCurl : ∀ y∈Ω,dOne (dChartOne (fun z=>realToComplexSlot (w z)) y)=
      registeredPrimitiveTheta (originalU E) H (Real.cos t) y)
    (x : SpaceTimeModel) (hx : x∈Ω) (hχ : chiAngle (originalU E x) t≠0)
    (known : let U := originalU E
      let p := registeredAngleMetric g U (fun _=>w) t
      let P₁ := registeredAngleFirst U Φ F H (fun _=>w) t
      let P₂ := registeredAngleSecond U H (fun _=>w) t
      ∀ i j,ricci p x i j=2*(emStress p (readRealTwo P₁) x i j+emStress p (readRealTwo P₂) x i j)) :
    ∀ i j,ricci g x i j=2*emStress g (readRealTwo F) x i j := by
  obtain ⟨W⟩ := actual_create_canonical_primitive Ω g E H P.ernst
  have N (y : SpaceTimeModel) (hy : y∈Ω) : w y 0=1-(registeredAngleDenPoly (originalU E)).eval y (Real.cos t) := by
    rw [actual_registered_den_poly_eval]
    exact wTime y hy
  obtain ⟨M,hM⟩ := actual_fit_prescribed_theta_primitive Ω (originalU E) H P.ernst.isOpen
    P.ernst.convex W (Real.cos t) ht w wSmooth N wCurl
  have e : M.angle t=w := hM
  have all : (∀ i j,ricci (registeredAngleMetric g (originalU E) M.angle t) x i j=
    2*(emStress (registeredAngleMetric g (originalU E) M.angle t)
      (readRealTwo (registeredAngleFirst (originalU E) Φ F H M.angle t)) x i j+
       emStress (registeredAngleMetric g (originalU E) M.angle t)
      (readRealTwo (registeredAngleSecond (originalU E) H M.angle t)) x i j)) := by
    have eg : registeredAngleMetric g (originalU E) M.angle t=
        registeredAngleMetric g (originalU E) (fun _=>w) t := by
      unfold registeredAngleMetric
      rw [e]
    have e₁ : registeredAngleFirst (originalU E) Φ F H M.angle t=
        registeredAngleFirst (originalU E) Φ F H (fun _=>w) t := by
      unfold registeredAngleFirst
      rw [e]
    have e₂ : registeredAngleSecond (originalU E) H M.angle t=
        registeredAngleSecond (originalU E) H (fun _=>w) t := by
      unfold registeredAngleSecond
      rw [e]
    rw [eg,e₁,e₂]
    exact known
  exact actual_off_shell_canonical_Einstein_recovers_original Ω g E Φ F H P M t x hx hχ all

#print axioms actual_off_shell_canonical_residual_reads_real_fields
#print axioms actual_off_shell_canonical_Einstein_recovers_original
#print axioms actual_off_shell_prescribed_Einstein_recovers_original
end
end EMClassification.Tod3.StationaryTransform
