import C30RSeatEndsTheActualLogRatioClockInEachGenuineNondegenerateRindlerWriterReadsItsExactScaledCovectorEvenOnTheUnequalOrdinaryClockZeroAxesR2
import C30RSeatEndsTheActualNormalizedAnnularMaterialWriterOfTheChargedEndIsExactlyItsOriginalScaledGaussianWriterInEveryGenuineReceivingChartAfterOneBoundedCorotatingPhaseR2
namespace EMClassification.C30RSeatEnds
open Set Function Filter Topology Matrix Tod4 Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)

/-- Here the written time is v+Γ/r on the original material writer.
The angular shift may include unbounded log time: its contribution
cancels before taking any derivative. -/
theorem the_clock_of_the_genuine_density_normalized_corotating_event_has_the_original_first_covector_at_scale_epsilon_with_no_angular_or_radial_error
 {C M:Type*}[TopologicalSpace C][ChartedSpace Ω C](j:ℝ→ℝ×C→M)(time:M→ℝ)(up:Bool)
 (Γ:C→ℝ)(gc:Continuous Γ)(gp:∀y,0<Γ y)(Φ:C×ℝ→C)(gi:∀t y,Γ (Φ (y,t))=Γ y)
 (w:ℝ)(timeRead:∀u∈Ioo (0:ℝ) w,∀v y,time (j u (v,y))=orientedStationaryTime up (v+Γ y/u))
 (i:C)(ε:ℝ)(ep:0<ε)(z:E)(zp:0<axisRead 1 z)(angular:chargedGaussianAngleProjection z∈(chartAt Ω i).target)
 (inside:Γ ((chartAt Ω i).symm (chargedGaussianAngleProjection z))*(ε*axisRead 1 z)<w):
 let X:=originalChargedScaledCorotatingEvent j i Γ Φ ε
 let σ:ℝ:=if up then 1 else -1
 ((time∘X)=ᶠ[𝓝 z] fun q=>σ/ε*(axisRead 0 q)) ∧
 ε • chartPartial (time∘X) z=σ • stationTime ∧ ∀G:Matrix Ix4 Ix4 ℝ,
 ε^2*c30rTod5ActualClockDualSquare G (chartPartial (time∘X) z)=c30rTod5ActualClockDualSquare G stationTime:=by
 intro X σ
 let e:=chartAt Ω i
 let u:=fun q:E=>e.symm (chargedGaussianAngleProjection q)
 let rad:=fun q:E=>ε*axisRead 1 q
 have uc:ContinuousAt u z:= (e.symm.continuousAt angular).comp chargedGaussianAngleProjection.continuous.continuousAt
 have rc:Continuous rad:=continuous_const.mul (axisRead 1).continuous
 have radial:0<rad z:=mul_pos ep zp
 have small1:∀ᶠ q in 𝓝 z,0<rad q:=rc.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds radial)
 have small2:∀ᶠ q in 𝓝 z,Γ (u q)*rad q<w:=((gc.continuousAt.comp uc).mul rc.continuousAt).preimage_mem_nhds (isOpen_Iio.mem_nhds inside)
 have domain:∀ᶠ q in 𝓝 z,0<rad q ∧ Γ (u q)*rad q<w:=small1.and small2
 have same:(time∘X)=ᶠ[𝓝 z] (fun q=>σ/ε*(axisRead 0 q)):=by
   filter_upwards [domain] with q h
   let x:=Φ (u q,-Real.log (rad q))
   have ix:Γ x=Γ (u q):=gi _ _
   have positive:0<Γ x*rad q:=mul_pos (gp _) h.1
   have bound:Γ x*rad q<w:=by rw [ix];exact h.2
   change time (j (Γ x*rad q) (axisRead 0 q/ε-1/rad q,x))=_
   rw [timeRead _ ⟨positive,bound⟩]
   have cancel:Γ x/(Γ x*rad q)=1/rad q:=by field_simp [(gp x).ne',h.1.ne']
   rw [cancel,sub_add_cancel]
   cases up <;>simp [orientedStationaryTime,σ] <;>ring
 let V:=(σ/ε) • axisRead 0
 have derivative:HasFDerivAt (time∘X) V z:=
   (show HasFDerivAt (fun q:E=>(σ/ε)*(axisRead 0 q)) V z from
      (axisRead 0).hasFDerivAt.const_smul (σ/ε)).congr_of_eventuallyEq same
 have cols:ε • chartPartial (time∘X) z=σ • stationTime:=by
   funext k
   simp only [Pi.smul_apply,chartPartial,derivative.fderiv]
   fin_cases k <;>simp [V,stationTime,axisRead,eAxis] <;>field_simp [ep.ne'] <;>ring
 refine ⟨same,cols,?_⟩
 intro G
 have eq:=congrArg (c30rTod5ActualClockDualSquare G) cols
 unfold c30rTod5ActualClockDualSquare at eq ⊢
 rw [frameTwoEval_smul_left,frameTwoEval_smul_right,frameTwoEval_smul_left,frameTwoEval_smul_right] at eq
 have sign:σ^2=1:=by cases up <;>norm_num [σ]
 calc
  _=ε*(ε*frameTwoEval G⁻¹ (chartPartial (time∘X) z) (chartPartial (time∘X) z)):=by ring
  _=σ*(σ*frameTwoEval G⁻¹ stationTime stationTime):=eq
  _=σ^2*frameTwoEval G⁻¹ stationTime stationTime:=by ring
  _=_:=by rw [sign,one_mul]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_clock_of_the_genuine_density_normalized_corotating_event_has_the_original_first_covector_at_scale_epsilon_with_no_angular_or_radial_error
