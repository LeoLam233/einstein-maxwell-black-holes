import TOD2_FORWARD_KN_ACTUAL_THE_REAL_RADIAL_AND_AXIAL_COORDINATES_ARE_THE_PARTS_OF_THE_SAME_REGISTERED_SECOND_POTENTIAL_AND_DETERMINE_U_EVEN_AT_ZERO_CHARGE_M39
import TOD2_FORWARD_KN_ACTUAL_THE_PHYSICAL_GAUSS_EQUALITY_ON_ANY_ORIGINAL_ROTATING_SECTION_FORCES_THE_TRUE_CLOSED_NEGATIVE_ELECTRIC_WEDGE_BEFORE_CHOOSING_A_RADIAL_COORDINATE_M40

/-! No model axis or polar coordinates. The same native second
potential generates both original real time contractions. Together
with the genuine horizontal Maxwell and ADM equations, this computes
db from the physical shift, spatial metric and electric gradient. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd StationaryRicci StationaryTransform ChartCovariance PairedGeometry StationaryRotation StationaryPrimitive SwitchedFlux KNConverse EMClassification.PairedFlux
open scoped Topology Matrix ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_negative_real_and_signed_imaginary_gradients_of_the_reduced_source_potential_are_the_two_genuine_time_contractions
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F H:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F H)
    (w:E→StationaryTransform.V4) (ws:∀i,ContDiffOn ℝ ∞ (fun z=>w z i) Ω)
    (wt:∀z∈Ω,w z 0=1-registeredAngleD (originalU Er) (Real.pi/2) z)
    (wc:∀z∈Ω,dOne (dChartOne (fun a=>realToComplexSlot (w a)) z)=registeredPrimitiveTheta (originalU Er) H 0 z)
    (x:E) (hx:x∈Ω) (un:originalU Er x≠0):
    let U:=originalU Er
    let V:=knActualOriginalReducedSecondPotential Er
    let p:=fun z=> -(V z).re
    let b:=fun z=>(V z).im
    let W:=fun _:ℝ=>w
    let G:=registeredAngleMetric g U W (Real.pi/2)
    let B:=registeredAngleSecond U H W (Real.pi/2)
    DifferentiableAt ℝ p x ∧ DifferentiableAt ℝ b x ∧
      ∀i:Ix4,readRealTwo B x 0 i= -fderiv ℝ p x (eAxis i) ∧
        physicalPointDual (G x) (readRealTwo B x) 1 0 i=fderiv ℝ b x (eAxis i) := by
  intro U V p b W G B
  have eq:V=(fun k=> -(1-U k)/U k):=by
    funext k
    change -(sinAngle (Real.pi/2))*(1-U k)/chiAngle (U k) (Real.pi/2)=_
    rw [kn_sZero_actual_angle_uses_U,show sinAngle (Real.pi/2)=1 by simp [sinAngle],neg_one_mul]
  have ed:DifferentiableAt ℝ Er x:=(P.ernst.ernstSmooth.contDiffAt (P.ernst.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have ud:DifferentiableAt ℝ U x:=by change DifferentiableAt ℝ (fun k=>(1-Er k)/2) x;fun_prop
  have vd:DifferentiableAt ℝ V x:=by
    rw [eq]
    have d:DifferentiableAt ℂ (fun k:ℂ=> -(1-k)/k) (U x):=by fun_prop (disch := assumption)
    exact (d.restrictScalars ℝ).comp x ud
  have pd:HasFDerivAt p (-(Complex.reCLM.comp (fderiv ℝ V x))) x:=(Complex.reCLM.hasFDerivAt.comp x vd.hasFDerivAt).neg
  have bd:HasFDerivAt b (Complex.imCLM.comp (fderiv ℝ V x)) x:=Complex.imCLM.hasFDerivAt.comp x vd.hasFDerivAt
  obtain ⟨phys,_,dual,_,_⟩:=actual_recovery_prescribed_zero_angle_rotation_has_both_complex_duals Ω g Er Φ F H P w ws wt wc x hx un
  refine ⟨pd.differentiableAt,bd.differentiableAt,?_⟩
  intro i
  have slot:=congrFun phys.2.2 i
  change iTwo (realToComplexSlot stationTime) (B x) i=fderiv ℝ V x (eAxis i) at slot
  rw [show iTwo (realToComplexSlot stationTime) (B x) i=B x 0 i by simp [iTwo,realToComplexSlot,stationTime,Fin.sum_univ_succ]] at slot
  refine ⟨?_,?_⟩
  · rw [pd.fderiv]
    change (B x 0 i).re= -(-((fderiv ℝ V x (eAxis i)).re))
    rw [neg_neg]
    exact congrArg Complex.re slot
  · rw [bd.fderiv,physicalPointDual_eq_coord,one_mul,dual.1]
    exact congrArg Complex.im slot

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_negative_real_and_signed_imaginary_gradients_of_the_reduced_source_potential_are_the_two_genuine_time_contractions
