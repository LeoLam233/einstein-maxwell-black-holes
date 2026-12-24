import integration_tod3.StationaryActualRealChartPrimitive
import integration_tod3.StationaryActualThetaFromOriginal
import integration_tod3.StationaryActualRegisteredParamRational

/-! The two true Poincaré solves in the same stationary flow
box, assembled into the single canonical regular primitive
family used by the actual rational Einstein residual. -/
namespace EMClassification.Tod3.StationaryTransform
open Set Filter StationaryRicci StationaryPrimitive Tod4
open scoped Topology ContDiff BigOperators
noncomputable section

structure ActualErnstPrimitiveBox (Ω : Set SpaceTimeModel) (g : Cov2)
    (E : SpaceTimeModel→ℂ) (H : SpaceTimeModel→Two) : Prop where
  isOpen : IsOpen Ω
  convex : Convex ℝ Ω
  anchor : ∃ o∈Ω,axisRead 0 o=0
  project : ∀ y∈Ω,gaugeTimeProjection (axisRead 0) (eAxis 0) y∈Ω
  ernstSmooth : ContDiffOn ℝ ∞ E Ω
  Hsmooth : ∀ i j,ContDiffOn ℝ ∞ (fun y=>H y i j) Ω
  ernstStationary : translationInvariantOn (eAxis 0) E Ω
  Hstationary : ∀ i j,translationInvariantOn (eAxis 0) (fun y=>H y i j) Ω
  frame : ∀ y∈Ω,∃ J : R4,IsUnit J.det ∧ g y=J.transpose*ηLorentzFour*J
  Hskew : ∀ y∈Ω,skew (H y)
  Hdual : ∀ y∈Ω,IsWrittenSelfDual g H y
  Hclosed : ∀ y∈Ω,dTwo (dChartTwo H y)=0
  Hcontract : ∀ y∈Ω,iTwo (realToComplexSlot stationTime) (H y)=chartPotentialOne E y

theorem actual_primitive_box_normalized_family
    (Ω : Set SpaceTimeModel) (g : Cov2) (E : SpaceTimeModel→ℂ) (H : SpaceTimeModel→Two)
    (P : ActualErnstPrimitiveBox Ω g E H) :
    ∃ w₀ wh : SpaceTimeModel→V4,
      (∀ i,ContDiffOn ℝ ∞ (fun y=>w₀ y i) Ω) ∧
      (∀ i,ContDiffOn ℝ ∞ (fun y=>wh y i) Ω) ∧
      (∀ s i,translationInvariantOn (eAxis 0) (fun y=>registeredPrimitive w₀ wh y s i) Ω) ∧
      (∀ y∈Ω,∀ s,registeredPrimitive w₀ wh y s 0=1-(registeredAngleDenPoly (originalU E)).eval y s) ∧
      (∀ y∈Ω,∀ s,dOne (dChartOne (fun z=>realToComplexSlot (registeredPrimitive w₀ wh z s)) y)=
        registeredPrimitiveTheta (originalU E) H s y) := by
  let U := originalU E
  obtain ⟨o,ho,hto⟩ := P.anchor
  have ns : ContDiffOn ℝ ∞ U Ω := by
    change ContDiffOn ℝ ∞ (fun y=>(1-E y)/2) Ω
    simp only [div_eq_mul_inv]
    exact (contDiffOn_const.sub P.ernstSmooth).mul contDiffOn_const
  have half (s : ℝ) : ∃ w : SpaceTimeModel→V4,
      (∀ i,ContDiffOn ℝ ∞ (fun y=>w y i) Ω) ∧
      (∀ i,translationInvariantOn (eAxis 0) (fun y=>w y i) Ω) ∧
      (∀ y∈Ω,w y 0=1-Complex.normSq (registeredPrimitiveChi U s y)) ∧
      (∀ y∈Ω,dOne (dChartOne (fun z=>realToComplexSlot (w z)) y)=registeredPrimitiveTheta U H s y) := by
    let G := realThetaProduction E H s
    let D := fun z=>Complex.normSq (registeredPrimitiveChi U s z)
    have hReads (y : SpaceTimeModel) (hy : y∈Ω) :
        (∀ i j,G y i j= -G y j i) ∧
        (∀ i j k,exteriorDerivative G y i j k=0) ∧
        (∀ j,G y 0 j=chartPartial D y j) ∧
        (∀ i j,DifferentiableAt ℝ (fun z=>registeredPrimitiveTheta U H s z i j) y) := by
      obtain ⟨J,hJ,hMet⟩ := P.frame y hy
      exact actual_fixed_chart_theta_from_Ernst g E H s y J hJ hMet
        (((P.ernstSmooth y hy).contDiffAt (P.isOpen.mem_nhds hy)).differentiableAt (by simp))
        (fun i j=>(((P.Hsmooth i j y hy).contDiffAt (P.isOpen.mem_nhds hy)).differentiableAt (by simp)))
        (P.Hskew y hy) (P.Hdual y hy) (P.Hclosed y hy) (P.Hcontract y hy)
    have hSmooth (y : SpaceTimeModel) (hy : y∈Ω) (i j : Ix) :=
      actual_registered_theta_smooth U H s y ∞
        ((ns y hy).contDiffAt (P.isOpen.mem_nhds hy))
        (fun a b=>(P.Hsmooth a b y hy).contDiffAt (P.isOpen.mem_nhds hy)) i j
    have hG : ∀ i j,ContDiffOn ℝ ∞ (fun y=>G y i j) Ω :=
      fun i j y hy=>(Complex.reCLM.contDiff.contDiffAt.comp y (hSmooth y hy i j).1).contDiffWithinAt
    have hD : ContDiffOn ℝ ∞ D Ω := fun y hy=>(hSmooth y hy 0 0).2.contDiffWithinAt
    have equiv (y : SpaceTimeModel) (hy : y∈Ω) :
        E (gaugeTimeProjection (axisRead 0) (eAxis 0) y)=E y ∧
          ∀ i j,H (gaugeTimeProjection (axisRead 0) (eAxis 0) y) i j=H y i j := by
      have e : gaugeTimeProjection (axisRead 0) (eAxis 0) y=y+(-(axisRead 0 y)) • eAxis 0 := by
        rw [gaugeTimeProjection_slot,sub_eq_add_neg,neg_smul]
      have hp : y+(-(axisRead 0 y)) • eAxis 0∈Ω := e ▸ P.project y hy
      refine ⟨?_,fun i j=>?_⟩
      · rw [e]
        exact P.ernstStationary _ y hy hp
      · rw [e]
        exact P.Hstationary i j _ y hy hp
    have Gbasic (y : SpaceTimeModel) (hy : y∈Ω) (i j : Ix) :
        G y i j=G (gaugeTimeProjection (axisRead 0) (eAxis 0) y) i j := by
      dsimp only [G,realThetaProduction,readRealTwo,registeredPrimitiveTheta,thetaForm,
        registeredPrimitiveChi,originalU,scaleForm]
      rw [(equiv y hy).1,(equiv y hy).2 i j]
    have Dbasic (y : SpaceTimeModel) (hy : y∈Ω) :
        D y=D (gaugeTimeProjection (axisRead 0) (eAxis 0) y) := by
      dsimp only [D,registeredPrimitiveChi,U,originalU]
      rw [(equiv y hy).1]
    obtain ⟨w,wS,wI,wT,wCurl⟩ := actual_normalized_real_chart_primitive Ω P.isOpen P.convex o ho hto
      G D hG hD P.project Gbasic Dbasic (fun y hy=>(hReads y hy).1)
      (fun y hy=>(hReads y hy).2.1) (fun y hy=>(hReads y hy).2.2.1)
    refine ⟨w,wS,wI,wT,fun y hy=>?_⟩
    funext i j
    have wd (a : Ix) : DifferentiableAt ℝ (fun z=>w z a) y :=
      ((wS a y hy).contDiffAt (P.isOpen.mem_nhds hy)).differentiableAt (by simp)
    rw [actual_realEmb_exterior w y wd,show realExteriorChart w y i j=writtenZetaExterior w y i j from rfl,wCurl y hy i j]
    have Q := actual_theta_entries_are_real (registeredPrimitiveChi U s)
      (fun z=>scaleForm (((s:ℂ)-1)/2) (H z)) y i j
    change ((registeredPrimitiveTheta U H s y i j).re:ℂ)=registeredPrimitiveTheta U H s y i j
    change (registeredPrimitiveTheta U H s y i j).im=0 at Q
    exact Complex.ext rfl Q.symm
  obtain ⟨w₀,R₀,I₀,T₀,C₀⟩ := half 0
  obtain ⟨wh,Rh,Ih,Th,Ch⟩ := half (1/2)
  refine ⟨w₀,wh,R₀,Rh,fun s i=>actual_registered_primitive_invariant w₀ wh Ω s i (I₀ i) (Ih i),
    fun y hy s=>?_,fun y hy s=>?_⟩
  · rw [actual_registered_den_poly_eval]
    exact actual_registered_primitive_time_slot U w₀ wh s y (T₀ y hy) (Th y hy)
  · exact actual_registered_primitive_curl U H w₀ wh s y
      (fun i=>((R₀ i y hy).contDiffAt (P.isOpen.mem_nhds hy)).differentiableAt (by simp))
      (fun i=>((Rh i y hy).contDiffAt (P.isOpen.mem_nhds hy)).differentiableAt (by simp))
      (C₀ y hy) (Ch y hy)

theorem actual_registered_primitive_rational
    (U : SpaceTimeModel→ℂ) (w₀ wh : SpaceTimeModel→V4) (Ω : Set SpaceTimeModel)
    (n : ℕ∞ω) (i : Ix)
    (R₀ : ∀ y∈Ω,ContDiffAt ℝ n (fun z=>w₀ z i) y)
    (Rh : ∀ y∈Ω,ContDiffAt ℝ n (fun z=>wh z i) y) :
    RationalJetOn (registeredAngleDenPoly U) Ω n (fun x s=>registeredPrimitive w₀ wh x s i) := by
  let D := registeredAngleDenPoly U
  let q := actual_ratJetOn_parameter D Ω n
  let c (a : ℝ) := actual_ratJetOn_const D Ω n a
  let x0 := actual_ratJetOn_sub D Ω n q (c 1)
  let C0 := actual_ratJetOn_mul D Ω n x0
    (actual_ratJetOn_sub D Ω n (actual_ratJetOn_mul D Ω n (c 2) q) (c 1))
  let Ch := actual_ratJetOn_mul D Ω n (actual_ratJetOn_mul D Ω n (c (-4)) q) x0
  exact actual_ratJetOn_add D Ω n
    (actual_ratJetOn_mul D Ω n C0 (actual_ratJetOn_chart D Ω n _ R₀))
    (actual_ratJetOn_mul D Ω n Ch (actual_ratJetOn_chart D Ω n _ Rh))

#print axioms actual_primitive_box_normalized_family
#print axioms actual_registered_primitive_rational
end
end EMClassification.Tod3.StationaryTransform

