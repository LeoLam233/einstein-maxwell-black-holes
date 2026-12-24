import integration_tod3.StationaryActualCanonicalLocalFamily
import integration_tod3.StationaryActualRankJointGeometry
import integration_tod3.StationaryActualRealChartPrimitive

/-! The stationary clauses of C30R local action for an arbitrary
written primitive, as actual translation invariance. Stationarity
of w is implied by dw=Θ and its written T-normalization. -/
namespace EMClassification.Tod3.StationaryTransform
open Set Filter StationaryRicci
open scoped Topology ContDiff
noncomputable section

theorem actual_prescribed_theta_primitive_stationary
    (Ω : Set SpaceTimeModel) (g : Cov2) (E : SpaceTimeModel→ℂ) (H : SpaceTimeModel→Two)
    (P : ActualErnstPrimitiveBox Ω g E H) (s : ℝ) (w : SpaceTimeModel→V4)
    (wS : ∀ i,ContDiffOn ℝ ∞ (fun y=>w y i) Ω)
    (wT : ∀ y∈Ω,w y 0=1-(registeredAngleDenPoly (originalU E)).eval y s)
    (wCurl : ∀ y∈Ω,dOne (dChartOne (fun z=>realToComplexSlot (w z)) y)=
      registeredPrimitiveTheta (originalU E) H s y) (i : Ix) :
    translationInvariantOn (eAxis 0) (fun y=>w y i) Ω := by
  let U := originalU E
  let D := fun y=>Complex.normSq (registeredPrimitiveChi U s y)
  have dW (y : SpaceTimeModel) (hy : y∈Ω) (a : Ix) :=
    ((wS a y hy).contDiffAt (P.isOpen.mem_nhds hy)).differentiableAt (by simp : (∞:ℕ∞ω)≠0)
  apply actual_zero_time_derivative_translation Ω P.convex (fun y=>w y i) (fun y hy=>dW y hy i)
  intro y hy
  obtain ⟨J,hJ,hMet⟩ := P.frame y hy
  have Ereg := (P.ernstSmooth y hy).contDiffAt (P.isOpen.mem_nhds hy)
  have TH := actual_fixed_chart_theta_from_Ernst g E H s y J hJ hMet (Ereg.differentiableAt (by simp))
    (fun a b=>((P.Hsmooth a b y hy).contDiffAt (P.isOpen.mem_nhds hy)).differentiableAt (by simp))
    (P.Hskew y hy) (P.Hdual y hy) (P.Hclosed y hy) (P.Hcontract y hy)
  have dD : DifferentiableAt ℝ D y :=
    ((actual_registered_theta_smooth U H s y ∞
      (((actual_originalU_smooth_on Ω E P.ernstSmooth) y hy).contDiffAt (P.isOpen.mem_nhds hy))
      (fun a b=>(P.Hsmooth a b y hy).contDiffAt (P.isOpen.mem_nhds hy)) 0 0).2).differentiableAt (by simp)
  have near : ∀ᶠ z in 𝓝 y,z∈Ω := P.isOpen.mem_nhds hy
  have w0 : (fun z=>w z 0)=ᶠ[𝓝 y] (fun z=>1-D z) := by
    filter_upwards [near] with z hz
    have e := wT z hz
    rw [actual_registered_den_poly_eval] at e
    exact e
  have wZeroRead : chartPartial (fun z=>w z 0) y i= -chartPartial D y i := by
    have dif := dD.hasFDerivAt.const_sub (1:ℝ)
    unfold chartPartial
    rw [w0.fderiv_eq,dif.fderiv]
    rfl
  have q := congrArg (fun T : Two=>(T 0 i).re) (wCurl y hy)
  have b : dOne (dChartOne (fun z=>realToComplexSlot (w z)) y) 0 i=(realExteriorChart w y 0 i:ℂ) :=
    actual_realEmb_exterior w y (dW y hy) 0 i
  change (dOne (dChartOne (fun z=>realToComplexSlot (w z)) y) 0 i).re=
    (registeredPrimitiveTheta U H s y 0 i).re at q
  rw [b,Complex.ofReal_re] at q
  have rwR : (registeredPrimitiveTheta U H s y 0 i).re=chartPartial D y i := TH.2.2.1 i
  rw [rwR] at q
  unfold realExteriorChart at q
  rw [wZeroRead] at q
  change chartPartial (fun z=>w z i) y 0=0
  linarith

theorem actual_received_rotation_slots_stationary
    (Ω : Set SpaceTimeModel) (g : Cov2) (E Φ : SpaceTimeModel→ℂ) (F H : SpaceTimeModel→Two)
    (P : ActualOriginalRotationChart Ω g E Φ F H) (t : ℝ) (w : SpaceTimeModel→V4)
    (wS : ∀ i,ContDiffOn ℝ ∞ (fun y=>w y i) Ω)
    (wT : ∀ y∈Ω,w y 0=1-registeredAngleD (originalU E) t y)
    (wCurl : ∀ y∈Ω,dOne (dChartOne (fun z=>realToComplexSlot (w z)) y)=
      registeredPrimitiveTheta (originalU E) H (Real.cos t) y)
    (phS : translationInvariantOn (eAxis 0) Φ Ω)
    (FS : ∀ i j,translationInvariantOn (eAxis 0) (fun y=>F y i j) Ω) :
    let U := originalU E
    let p := registeredAngleMetric g U (fun _=>w) t
    let P₁ := registeredAngleFirst U Φ F H (fun _=>w) t
    let P₂ := registeredAngleSecond U H (fun _=>w) t
    (∀ i j,translationInvariantOn (eAxis 0) (fun y=>p y i j) Ω) ∧
    (∀ i j,translationInvariantOn (eAxis 0) (fun y=>P₁ y i j) Ω) ∧
    (∀ i j,translationInvariantOn (eAxis 0) (fun y=>P₂ y i j) Ω) := by
  let U := originalU E
  have wNorm (y : SpaceTimeModel) (hy : y∈Ω) : w y 0=1-(registeredAngleDenPoly U).eval y (Real.cos t) := by
    rw [actual_registered_den_poly_eval]
    exact wT y hy
  have wStat (i : Ix) := actual_prescribed_theta_primitive_stationary Ω g E H P.ernst (Real.cos t) w
    wS wNorm wCurl i
  have US : translationInvariantOn (eAxis 0) U Ω := by
    intro r y hy hz
    unfold U originalU
    rw [P.ernst.ernstStationary r y hy hz]
  refine ⟨(actual_registered_metric_stationary g U (fun _=>w) Ω t P.gStationary US wStat).2,?_,?_⟩
  · intro i j r y hy hz
    have eW : w (y+r • eAxis 0)=w y := funext (fun a=>wStat a r y hy hz)
    have eH : H (y+r • eAxis 0)=H y := by funext a b; exact P.ernst.Hstationary a b r y hy hz
    have eF : F (y+r • eAxis 0)=F y := by funext a b; exact FS a b r y hy hz
    change registeredAngleFirst U Φ F H (fun _=>w) t (y+r • eAxis 0) i j=
      registeredAngleFirst U Φ F H (fun _=>w) t y i j
    unfold registeredAngleFirst rankScaledField rankUnscaledField registeredAngleD
    dsimp only
    rw [eW,US r y hy hz,phS r y hy hz,eF,eH]
  · intro i j r y hy hz
    have eW : w (y+r • eAxis 0)=w y := funext (fun a=>wStat a r y hy hz)
    have eH : H (y+r • eAxis 0)=H y := by funext a b; exact P.ernst.Hstationary a b r y hy hz
    change registeredAngleSecond U H (fun _=>w) t (y+r • eAxis 0) i j=
      registeredAngleSecond U H (fun _=>w) t y i j
    unfold registeredAngleSecond rankScaledField rankUnscaledField registeredAngleD
    dsimp only
    rw [eW,US r y hy hz,eH]

#print axioms actual_prescribed_theta_primitive_stationary
#print axioms actual_received_rotation_slots_stationary
end
end EMClassification.Tod3.StationaryTransform

