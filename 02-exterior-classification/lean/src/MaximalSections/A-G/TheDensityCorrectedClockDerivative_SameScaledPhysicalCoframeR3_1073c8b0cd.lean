import C30RTod5TheActualDensityCorrectedStationaryClockAndNormalizedRadialLogHaveTheirOwnFullGaussianDifferentialsR2
import C30RTod5TheNormalizedDensityTimeAndLogDepthHaveOneTrueScaledGaussianLinearFrameAndItsExactDiagonalModelR3
import C30RTod5TheActualNormalizedDensityClockHasItsExactNegativeInverseSquareInTheOriginalGaussianSlotsR2
import C30RTod5TheSameDegeneratePowerClockColumnsAreOneTrueInvertibleNativePhysicalCoframeR3

namespace EMClassification.Tod4
open Set Function Filter Matrix ContinuousLinearMap WedgeEdge
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryPrimitive
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "E" => (ℝ×ℝ)
local notation "N" => C30RTod5GaussianChartModel
local notation "X" => SpaceTimeModel

def c30rTod5WriteActualNativeGaussianPhase : X→L[ℝ]N :=
 (axisRead 0).prod ((axisRead 1).prod ((axisRead 2).prod (axisRead 3)))

def c30rTod5ReadActualNativeGaussianPhase : N→L[ℝ]X :=
 c30rTod5GaussianNativeClockFrame 0 1 1

theorem c30rTod5_the_unscaled_actual_four_coordinate_legs_are_one_exact_inverse_to_the_native_phase
    (u:N):c30rTod5WriteActualNativeGaussianPhase (c30rTod5ReadActualNativeGaussianPhase u)=u := by
  have e(i j:Ix4):axisRead i (eAxis j)=if i=j then 1 else 0:=by simp [axisRead,eAxis,eq_comm]
  let J:=c30rTod5ReadActualNativeGaussianPhase
  have a:J u=u.1 • eAxis 0+u.2.1 • eAxis 1+(u.2.2.1 • eAxis 2+u.2.2.2 • eAxis 3):=by
    change c30rTod5GaussianNativeClockFrame 0 1 1 u=_
    rw [c30rTod5_the_same_gaussian_power_clock_frame_writes_the_original_columns]
    simp [c30rTod5GaussianSpatialTemporalColumns,add_assoc]
  change (axisRead 0 (J u),axisRead 1 (J u),(axisRead 2 (J u),axisRead 3 (J u)))=u
  rw [a]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    simp only [map_add,map_smul,smul_eq_mul,e] <;> norm_num

theorem c30rTod5_the_literal_density_clock_and_log_depth_have_the_true_written_four_covectors_and_their_exact_scaled_coframe_readings
    (Γ:E→ℝ)(σ:ℝ)(σ₂:σ^2=1)(z:X)
    (gp:0<Γ (axisRead 2 z,axisRead 3 z))(rp:0<axisRead 1 z)
    (gS:ContDiffAt ℝ ∞ Γ (axisRead 2 z,axisRead 3 z))(W:E) :
    let Q:=c30rTod5WriteActualNativeGaussianPhase
    let a:=(Q z).2.2
    let t:=c30rTod5RawPhysicalDensityTime Γ σ ∘ Q
    let ℓ:=c30rTod5RawPhysicalDensityDepth Γ ∘ Q
    let r:=(Q z).2.1
    let x:=r/Γ a
    let d:=fderiv ℝ Γ a
    let L:=c30rTod5ActualDensityClockGaussianFrame (Γ a) x σ d W
    let J:=(c30rTod5ReadActualNativeGaussianPhase).comp L
    ContDiffAt ℝ ∞ t z ∧ ContDiffAt ℝ ∞ ℓ z ∧ Function.Bijective J ∧
    chartPartial t z=σ • c30rTod5PhysicalDensityClockCovector (Γ a) r (d (1,0)) (d (0,1)) ∧
    (∀v:N,fderiv ℝ t z (J v)=x⁻¹*v.1) ∧ (∀v:N,fderiv ℝ ℓ z (J v)= -v.2.1) := by
  intro Q a t ℓ r x d L J
  have gd:DifferentiableAt ℝ Γ a:=gS.differentiableAt (by simp)
  have gP:0<Γ a:=gp
  have rP:0<r:=rp
  have xP:0<x:=div_pos rP gP
  have eqr:(Γ a)*x=r:=by change Γ a*(r/Γ a)=r;field_simp [gP.ne']
  have ss:ContDiffAt ℝ ∞ (Γ ∘ (fun p:X=>(axisRead 2 p,axisRead 3 p))) z:=
    gS.comp z ((axisRead 2).contDiff.contDiffAt.prodMk (axisRead 3).contDiff.contDiffAt)
  have rr:ContDiffAt ℝ ∞ (fun p:X=>axisRead 1 p) z:=(axisRead 1).contDiff.contDiffAt
  have tt:ContDiffAt ℝ ∞ t z:=by
    change ContDiffAt ℝ ∞ (fun p:X=>σ*(axisRead 0 p+Γ (axisRead 2 p,axisRead 3 p)/(axisRead 1 p))) z
    exact (contDiffAt_const : ContDiffAt ℝ ∞ (fun _:X=>σ) z).mul
      ((axisRead 0).contDiff.contDiffAt.add (ss.div rr rP.ne'))
  have ll:ContDiffAt ℝ ∞ ℓ z:=by
    change ContDiffAt ℝ ∞ (fun p:X=>Real.log (Γ (axisRead 2 p,axisRead 3 p))-Real.log (axisRead 1 p)) z
    exact (ss.log gP.ne').sub (rr.log rP.ne')
  obtain ⟨td,ld,read⟩:=c30rTod5_the_same_true_density_clock_and_depth_pay_their_full_original_time_radial_and_angular_differentials Γ σ (Q z) rP gP gd
  have tr:fderiv ℝ t z=(fderiv ℝ (c30rTod5RawPhysicalDensityTime Γ σ) (Q z)).comp Q:=by
    change fderiv ℝ (c30rTod5RawPhysicalDensityTime Γ σ ∘ Q) z=_
    rw [fderiv_comp z td Q.differentiableAt,Q.fderiv]
  have lr:fderiv ℝ ℓ z=(fderiv ℝ (c30rTod5RawPhysicalDensityDepth Γ) (Q z)).comp Q:=by
    change fderiv ℝ (c30rTod5RawPhysicalDensityDepth Γ ∘ Q) z=_
    rw [fderiv_comp z ld Q.differentiableAt,Q.fderiv]
  obtain ⟨bij,co⟩:=c30rTod5_the_density_clock_frame_is_bijective_and_its_actual_time_and_depth_have_the_literal_normalized_readings
    (Γ a) x σ gP xP σ₂ d W
  have QJ(v:N):Q (J v)=L v:=c30rTod5_the_unscaled_actual_four_coordinate_legs_are_one_exact_inverse_to_the_native_phase (L v)
  have axes(i j:Ix4):axisRead i (eAxis j)=if i=j then 1 else 0:=by simp [axisRead,eAxis,eq_comm]
  have e0:Q (eAxis 0)=(1,0,(0,0)):=by ext <;> simp [Q,c30rTod5WriteActualNativeGaussianPhase,axes]
  have e1:Q (eAxis 1)=(0,1,(0,0)):=by ext <;> simp [Q,c30rTod5WriteActualNativeGaussianPhase,axes]
  have e2:Q (eAxis 2)=(0,0,(1,0)):=by ext <;> simp [Q,c30rTod5WriteActualNativeGaussianPhase,axes]
  have e3:Q (eAxis 3)=(0,0,(0,1)):=by ext <;> simp [Q,c30rTod5WriteActualNativeGaussianPhase,axes]
  have dZero:d (0,0)=0:=d.map_zero
  refine ⟨tt,ll,(c30rTod5_the_actual_gaussian_power_clock_shear_has_an_exact_full_native_inverse 0 1 1 (by norm_num) zero_lt_one).comp bij,?_,?_,?_⟩
  · funext i
    unfold chartPartial
    rw [tr,ContinuousLinearMap.comp_apply,(read (Q (eAxis i))).1]
    change σ*((Q (eAxis i)).1+d (Q (eAxis i)).2.2/r-Γ a*(Q (eAxis i)).2.1/r^2)=_
    fin_cases i
    · simp [e0,c30rTod5PhysicalDensityClockCovector,dZero]
    · simp [e1,c30rTod5PhysicalDensityClockCovector,dZero,neg_div]
    · simp [e2,c30rTod5PhysicalDensityClockCovector]
    · simp [e3,c30rTod5PhysicalDensityClockCovector]
  · intro v
    rw [tr,ContinuousLinearMap.comp_apply,QJ,(read (L v)).1]
    have A:σ*((L v).1+d (L v).2.2/r-Γ a*(L v).2.1/r^2)=v.1/x:=by
      have h:=(co v).1
      rwa [eqr] at h
    exact A.trans (by ring)
  · intro v
    rw [lr,ContinuousLinearMap.comp_apply,QJ,(read (L v)).2]
    have h:=(co v).2
    rwa [eqr] at h

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_literal_density_clock_and_log_depth_have_the_true_written_four_covectors_and_their_exact_scaled_coframe_readings
