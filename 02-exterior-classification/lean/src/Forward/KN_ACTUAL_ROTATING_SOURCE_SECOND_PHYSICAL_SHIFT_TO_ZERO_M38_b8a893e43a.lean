import integration_tod3.RecoveryActualTheRegisteredSecondPotentialForcesEveryStaticElectricLapseRowWithoutADifferentialAssumption
import integration_tod3.RecoveryActualRoundFieldRecognition

/-! The angular component of T cannot be discarded on rotating data.
Instead the true pure-electric wedge kills spatial pairs, so even
when X is nonzero the original time contraction gives N E_i.
The real part of the genuine complex second potential is 1-r on a
whole polar germ; no normal electric rows or derivative of b is input. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 StationaryTransform StationaryRicci StationaryRotation SpinClifford
  RestHarmonic PairedGeometry KNConverse ChartCovariance
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000
local notation "E" => SpaceTimeModel

theorem kn_actual_real_part_of_the_rotating_second_potential_is_negative_p
    (r b:ℝ) (rp:0<r):
    (-(1-(Complex.mk r (-b))⁻¹)/(Complex.mk r (-b))⁻¹).re=1-r := by
  have non:Complex.mk r (-b)≠0:=fun h=>rp.ne' (congrArg Complex.re h)
  have c (z:ℂ) (z0:z≠0):-(1-z⁻¹)/z⁻¹=1-z:=by field_simp [z0];ring
  rw [c _ non]
  rfl

theorem kn_actual_rotating_registered_second_potential_in_an_original_angular_box_determines_its_time_row_without_a_shift_assumption
    (Ω:Set E) (g:Cov2) (Epot Φ:E→ℂ) (F H:E→Two) (P:ActualOriginalRotationChart Ω g Epot Φ F H)
    (w:E→StationaryTransform.V4) (wSm:∀i,ContDiffOn ℝ ∞ (fun y=>w y i) Ω)
    (wT:∀y∈Ω,w y 0=1-registeredAngleD (originalU Epot) (Real.pi/2) y)
    (wC:∀y∈Ω,dOne (dChartOne (fun z=>realToComplexSlot (w z)) y)=registeredPrimitiveTheta (originalU Epot) H 0 y)
    (x:E) (hx:x∈Ω) (b:E→ℝ) (rp:0<axisRead 1 x)
    (scalar:∀ᶠ z in 𝓝 x,originalU Epot z=(Complex.mk (axisRead 1 z) (-(b z)))⁻¹):
    let U:=originalU Epot
    let W:=fun _:ℝ=>w
    let B:=registeredAngleSecond U H W (Real.pi/2)
    ∀i:Ix3,readRealTwo B x 0 i.succ= -(axisRead 1 (eAxis i.succ)) := by
  intro U W B
  have nz₀:Complex.mk (axisRead 1 x) (-(b x))≠0:=fun h=>rp.ne' (congrArg Complex.re h)
  have un:U x≠0:=by rw [show U x=_ from scalar.self_of_nhds];exact inv_ne_zero nz₀
  obtain ⟨phys,_,_⟩:=actual_recovery_prescribed_zero_angle_rotation_has_both_complex_duals Ω g Epot Φ F H P w wSm wT wC x hx un
  let pot:=fun z:E=>manuscriptV₂ Epot (sinAngle (Real.pi/2)) z/chiAngle (U z) (Real.pi/2)
  have form (z:E):pot z= -(1-U z)/U z:=by
    change -(sinAngle (Real.pi/2))*(1-U z)/chiAngle (U z) (Real.pi/2)=_
    rw [kn_sZero_actual_angle_uses_U,show sinAngle (Real.pi/2)=1 by simp [sinAngle],neg_one_mul]
  have near:∀ᶠ z in 𝓝 x,0<axisRead 1 z:=(axisRead 1).continuous.continuousAt.eventually (Ioi_mem_nhds rp)
  have real:(fun z:E=>(pot z).re)=ᶠ[𝓝 x](fun z=>1-axisRead 1 z):=by
    filter_upwards [scalar,near] with z hz hr
    rw [form,show U z=_ from hz]
    exact kn_actual_real_part_of_the_rotating_second_potential_is_negative_p (axisRead 1 z) (b z) hr
  have ed:DifferentiableAt ℝ Epot x:=(P.ernst.ernstSmooth.contDiffAt (P.ernst.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have ud:DifferentiableAt ℝ U x:=by
    change DifferentiableAt ℝ (fun z=>(1-Epot z)/2) x
    fun_prop
  have d:DifferentiableAt ℝ pot x:=by
    rw [show pot=(fun z=> -(1-U z)/U z) from funext form]
    have k:DifferentiableAt ℂ (fun z:ℂ=> -(1-z)/z) (U x):=by fun_prop (disch := assumption)
    exact (k.restrictScalars ℝ).comp x ud
  have dr:=((Complex.reCLM.hasFDerivAt.comp x d.hasFDerivAt).fderiv)
  have row:Complex.reCLM.comp (fderiv ℝ pot x)= -(axisRead 1):=by
    calc _=fderiv ℝ (fun z:E=>(pot z).re) x:=dr.symm
         _=fderiv ℝ (fun z:E=>1-axisRead 1 z) x:=real.fderiv_eq
         _= -(axisRead 1):=by
           have h:HasFDerivAt (fun z:E=>1-axisRead 1 z) (0-axisRead 1) x:=
             (hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) x).sub (axisRead 1).hasFDerivAt
           rw [zero_sub] at h
           exact h.fderiv
  intro i
  have slot:=congrFun phys.2.2 i.succ
  change iTwo (realToComplexSlot stationTime) (B x) i.succ=fderiv ℝ pot x (eAxis i.succ) at slot
  have time:iTwo (realToComplexSlot stationTime) (B x) i.succ=B x 0 i.succ:=by simp [iTwo,realToComplexSlot,stationTime,Fin.sum_univ_succ]
  rw [time] at slot
  have result:=congrArg (fun J:E→L[ℝ]ℝ=>J (eAxis i.succ)) row
  exact (congrArg Complex.re slot).trans result

theorem kn_actual_the_rotating_pure_electric_twoform_time_row_is_the_physical_lapse_times_normal_field_even_when_the_shift_does_not_vanish
    (F:Cov2) (x:E) (N:ℝ) (E₂:(Ix4→ℝ)→ℝ)
    (pure:∀v w,frameTwoEval (F x) v w= -N*(v 0*E₂ w-w 0*E₂ v))
    (time:∀i:Ix3,F x 0 i.succ= -(axisRead 1 (eAxis i.succ))):
    ∀i:Ix3,axisRead 1 (eAxis i.succ)=N*E₂ (frameUnit i.succ) := by
  intro i
  have h:=pure (frameUnit 0) (frameUnit i.succ)
  rw [frameTwoEval_axes,time,show (frameUnit 0) 0=(1:ℝ) by simp [frameUnit],
    show (frameUnit i.succ) 0=(0:ℝ) by simp [frameUnit,Fin.succ_ne_zero],one_mul,zero_mul,sub_zero] at h
  linarith only [h]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_rotating_registered_second_potential_in_an_original_angular_box_determines_its_time_row_without_a_shift_assumption
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_rotating_pure_electric_twoform_time_row_is_the_physical_lapse_times_normal_field_even_when_the_shift_does_not_vanish
