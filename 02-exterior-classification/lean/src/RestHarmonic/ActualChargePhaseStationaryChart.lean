import TOD2_REALIZATION_KN_PHYSICAL_DYONIC_PHASE_ELECTROVAC_R3
import integration_tod3.RestActualPhysicalErnstEndRead
import integration_tod3.StationaryActualBoxComplexForms

/-! A single unit complex phase rotates the physical electric/magnetic
pair in the original chosen orientation. Both true Maxwell equations,
the real source, the closed corrected twist, and the harmonic metric
survive unchanged, including when the written chart has sign −1. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 StationaryTransform
open EMClassification.KNConverse
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000

def restActualChargePhaseField (q : ℂ) (σ : ℝ) (g F : Cov2) : Cov2 :=
  fun z=>q.re • F z-q.im • restWrittenSignedDual σ g F z

def restActualChargePhaseElectric (q : ℂ) (a b : SpaceTimeModel→ℝ) : SpaceTimeModel→ℝ :=
  fun z=>q.re*a z-q.im*b z

def restActualChargePhaseMagnetic (q : ℂ) (a b : SpaceTimeModel→ℝ) : SpaceTimeModel→ℝ :=
  fun z=>q.im*a z+q.re*b z

theorem rest_mass_actual_phase_true_signed_Hodge
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V) (q : ℂ)
    (z : SpaceTimeModel) (hz : z∈V) :
    restWrittenSignedDual C.orientation C.metric
      (restActualChargePhaseField q C.orientation C.metric C.faraday) z=
        q.im • C.faraday z+q.re • restWrittenSignedDual C.orientation C.metric C.faraday z := by
  let σ := C.orientation
  let g := C.metric
  let F := C.faraday
  let B := restActualChargePhaseField q σ g F
  obtain ⟨J,hJ,hG⟩ := C.LorentzFrame z hz
  have star2 := rest_written_actual_Hodge_square g F z J hJ hG (C.skew z hz)
  have sq : σ*σ=1 := by rcases C.sign with h|h <;> simp [σ,h]
  have E (i j : Ix4) : B z i j=q.re*F z i j+(-q.im*σ)*hodgeTwo g F z i j := by
    change q.re*F z i j-q.im*(σ*hodgeTwo g F z i j)=_
    ring
  ext i j
  change σ*hodgeTwo g B z i j=q.im*F z i j+q.re*(σ*hodgeTwo g F z i j)
  rw [actual_Hodge_point_linearity g F (hodgeTwo g F) z B q.re (-q.im*σ) E i j,star2,Matrix.neg_apply]
  linear_combination (q.im*F z i j)*sq

theorem rest_mass_actual_phase_preserves_physical_original_electrovac
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V) (q : ℂ) (q0 : Complex.normSq q=1)
    (z : SpaceTimeModel) (hz : z∈V) :
    EinsteinMaxwellAt C.metric (restActualChargePhaseField q C.orientation C.metric C.faraday) z := by
  let g := C.metric
  let F := C.faraday
  let P := actualWrittenComplexField g F
  let q' : ℂ := ⟨q.re,C.orientation*q.im⟩
  have q'0 : Complex.normSq q'=1 := by
    rw [Complex.normSq_apply] at q0
    change q.re*q.re+(C.orientation*q.im)*(C.orientation*q.im)=1
    rcases C.sign with h|h <;> rw [h] <;> linear_combination q0
  have O (y : SpaceTimeModel) (hy : y∈V) : (F y).transpose= -F y := by
    ext i j
    exact C.skew y hy j i
  have Sm := actual_complexPair_smooth F (hodgeTwo g F) V C.fieldSmooth
    (actual_chart_hodge_smooth_slots g F V C.metricSmooth C.fieldSmooth C.negativeDet)
  have d (i j : Ix4) : DifferentiableAt ℝ (fun w=>P w i j) z :=
    ((Sm i j z hz).contDiffAt (C.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have C0 : dTwo (dChartTwo P z)=0 :=
    actual_closed_of_real_imaginary_closed P z d (C.physical z hz).2.1 (C.physical z hz).2.2
  have D : ∀ᶠ y in 𝓝 z,IsWrittenSelfDual g P y := (C.isOpen.eventually_mem hz).mono (fun y hy=>by
    obtain ⟨J,hJ,hG⟩ := C.LorentzFrame y hy
    exact actual_complexField_selfDual_of_frame g F y J hJ hG (O y hy))
  obtain ⟨J,hJ,hG⟩ := C.LorentzFrame z hz
  have M := kn_native_unit_complex_phase_preserves_true_electrovac g P z J hJ hG
    (isUnit_iff_ne_zero.mpr (C.negativeDet z hz).ne)
    (actual_complexPair_skew F (hodgeTwo g F) z (O z hz) (actual_hodge_chartMatrix_skew g F z))
    d C0 D (C.physical z hz) q' q'0
  have R : readRealTwo (fun w=>scaleForm q' (P w))=restActualChargePhaseField q C.orientation g F := by
    funext w
    ext i j
    change (q'*(P w i j)).re=q.re*F w i j-q.im*(C.orientation*hodgeTwo g F w i j)
    rw [Complex.mul_re]
    change q.re*F w i j-(C.orientation*q.im)*hodgeTwo g F w i j=_
    ring
  exact R ▸ M

theorem rest_mass_actual_charge_phase_scalar_derivatives
    (q : ℂ) (a b : SpaceTimeModel→ℝ) (z : SpaceTimeModel) (i : Ix4)
    (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) :
    chartPartial (restActualChargePhaseElectric q a b) z i=
      q.re*chartPartial a z i-q.im*chartPartial b z i ∧
    chartPartial (restActualChargePhaseMagnetic q a b) z i=
      q.im*chartPartial a z i+q.re*chartPartial b z i := by
  unfold restActualChargePhaseElectric restActualChargePhaseMagnetic
  constructor
  · rw [actual_partial_sub _ _ z i (ha.const_mul _) (hb.const_mul _),
      actual_partial_const_mul _ _ z i ha,actual_partial_const_mul _ _ z i hb]
  · rw [actual_written_partial_add _ _ z i (ha.const_mul _) (hb.const_mul _),
      actual_partial_const_mul _ _ z i ha,actual_partial_const_mul _ _ z i hb]

def RestActualStationaryChart.toActualChargePhase
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V) (q : ℂ) (q0 : Complex.normSq q=1) :
    RestActualStationaryChart V := by
  let g := C.metric
  let F := C.faraday
  let s := C.orientation
  let P := restActualChargePhaseField q s g F
  let a := C.electric
  let b := C.magnetic
  have hD (i j : Ix4) : ContDiffOn ℝ ∞ (fun z=>restWrittenSignedDual s g F z i j) V :=
    contDiffOn_const.mul (actual_chart_hodge_smooth_slots g F V C.metricSmooth C.fieldSmooth C.negativeDet i j)
  have diff (z : SpaceTimeModel) (hz : z∈V) :
      DifferentiableAt ℝ a z ∧ DifferentiableAt ℝ b z :=
    ⟨((C.electricSmooth z hz).contDiffAt (C.isOpen.mem_nhds hz)).differentiableAt (by simp),
      ((C.magneticSmooth z hz).contDiffAt (C.isOpen.mem_nhds hz)).differentiableAt (by simp)⟩
  refine {
    isOpen:=C.isOpen
    metric:=g
    faraday:=P
    electric:=restActualChargePhaseElectric q a b
    magnetic:=restActualChargePhaseMagnetic q a b
    orientation:=s
    sign:=C.sign
    metricSmooth:=C.metricSmooth
    fieldSmooth:=fun i j=>(contDiffOn_const.mul (C.fieldSmooth i j)).sub (contDiffOn_const.mul (hD i j))
    electricSmooth:=(contDiffOn_const.mul C.electricSmooth).sub (contDiffOn_const.mul C.magneticSmooth)
    magneticSmooth:=(contDiffOn_const.mul C.electricSmooth).add (contDiffOn_const.mul C.magneticSmooth)
    symmetric:=C.symmetric
    negativeDet:=C.negativeDet
    timelike:=C.timelike
    LorentzFrame:=C.LorentzFrame
    stationaryMetric:=C.stationaryMetric
    skew:=?_
    electricRead:=?_
    magneticRead:=?_
    harmonicDensity:=C.harmonicDensity
    physical:=rest_mass_actual_phase_preserves_physical_original_electrovac C q q0 }
  · intro z hz i j
    have alt := actual_hodge_chartMatrix_skew g F z
    have xy : hodgeTwo g F z i j= -hodgeTwo g F z j i := congrArg (fun A : Mat=>A j i) alt
    change q.re*F z i j-q.im*(s*hodgeTwo g F z i j)= -(q.re*F z j i-q.im*(s*hodgeTwo g F z j i))
    have fxy : F z i j= -F z j i := C.skew z hz i j
    rw [xy,fxy]
    ring
  · intro z hz i
    have dd := (diff z hz)
    rw [(rest_mass_actual_charge_phase_scalar_derivatives q a b z i dd.1 dd.2).1,
      C.electricRead z hz,C.magneticRead z hz]
    rfl
  · intro z hz i
    have dd := (diff z hz)
    rw [(rest_mass_actual_charge_phase_scalar_derivatives q a b z i dd.1 dd.2).2,
      C.electricRead z hz,C.magneticRead z hz,rest_mass_actual_phase_true_signed_Hodge C q z hz]
    rfl

theorem rest_mass_actual_unit_phase_same_Ernst_and_rotated_Phi
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V) (q : ℂ) (q0 : Complex.normSq q=1)
    (ψ : SpaceTimeModel→ℝ) (z : SpaceTimeModel) :
    let P := C.toActualChargePhase q q0
    P.complexPotential z=q*C.complexPotential z ∧ P.ernst ψ z=C.ernst ψ z := by
  intro P
  have norm : q.re^2+q.im^2=1 := by rw [Complex.normSq_apply] at q0; nlinarith only [q0]
  let a := C.electric z
  let b := C.magnetic z
  have sq : (q.re*a-q.im*b)^2+(q.im*a+q.re*b)^2=a^2+b^2 := by
    linear_combination (a^2+b^2)*norm
  constructor
  · apply Complex.ext <;>
      simp [RestActualStationaryChart.complexPotential,P,RestActualStationaryChart.toActualChargePhase,
        restActualChargePhaseElectric,restActualChargePhaseMagnetic,Complex.mul_re,Complex.mul_im,add_comm]
  · have E : -C.metric z 0 0-(q.re*a-q.im*b)^2-(q.im*a+q.re*b)^2=
        -C.metric z 0 0-a^2-b^2 := by linarith only [sq]
    change ((-C.metric z 0 0-(q.re*a-q.im*b)^2-(q.im*a+q.re*b)^2:ℝ):ℂ)+Complex.I*(ψ z:ℂ)=_
    rw [E]
    rfl

theorem rest_mass_actual_unit_phase_same_corrected_twist
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V) (q : ℂ) (q0 : Complex.normSq q=1)
    (z : SpaceTimeModel) (hz : z∈V) (i : Ix4) :
    let P := C.toActualChargePhase q q0
    restActualWrittenCorrectedTwist P.metric P.electric P.magnetic P.orientation z i=
      restActualWrittenCorrectedTwist C.metric C.electric C.magnetic C.orientation z i := by
  intro P
  let a := C.electric
  let b := C.magnetic
  have ha : DifferentiableAt ℝ a z :=
    ((C.electricSmooth z hz).contDiffAt (C.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have hb : DifferentiableAt ℝ b z :=
    ((C.magneticSmooth z hz).contDiffAt (C.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have H := rest_mass_actual_charge_phase_scalar_derivatives q a b z i ha hb
  have norm : q.re^2+q.im^2=1 := by rw [Complex.normSq_apply] at q0; nlinarith only [q0]
  unfold restActualWrittenCorrectedTwist
  change C.orientation*hodgeTwo C.metric (restWrittenTimeExterior C.metric) z 0 i-
    2*((q.re*a z-q.im*b z)*chartPartial (restActualChargePhaseMagnetic q a b) z i-
      (q.im*a z+q.re*b z)*chartPartial (restActualChargePhaseElectric q a b) z i)=_
  rw [H.1,H.2]
  linear_combination (-2*(a z*chartPartial b z i-b z*chartPartial a z i))*norm

def RestActualNormalizedTwistOnChart.toActualChargePhase
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ : ℝ}
    (T : RestActualNormalizedTwistOnChart C τ) (q : ℂ) (q0 : Complex.normSq q=1) :
    RestActualNormalizedTwistOnChart (C.toActualChargePhase q q0) τ where
  ψ := T.ψ
  smooth := T.smooth
  normalized := T.normalized
  sameDifferential := fun z hz i=>
    (T.sameDifferential z hz i).trans (rest_mass_actual_unit_phase_same_corrected_twist C q q0 z hz i.succ).symm

#print axioms rest_mass_actual_phase_true_signed_Hodge
#print axioms rest_mass_actual_phase_preserves_physical_original_electrovac
#print axioms rest_mass_actual_charge_phase_scalar_derivatives
#print axioms RestActualStationaryChart.toActualChargePhase
#print axioms rest_mass_actual_unit_phase_same_Ernst_and_rotated_Phi
#print axioms rest_mass_actual_unit_phase_same_corrected_twist
#print axioms RestActualNormalizedTwistOnChart.toActualChargePhase
end
end EMClassification.Tod3.RestHarmonic
