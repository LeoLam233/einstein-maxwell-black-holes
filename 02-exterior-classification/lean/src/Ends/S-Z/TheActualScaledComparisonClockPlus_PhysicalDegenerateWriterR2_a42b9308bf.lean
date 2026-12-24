import C30RSeatEndsTheOriginalDegenerateScaledCorotatingEventReadsItsOwnRegisteredStationaryTimeAsTheExactFirstCovectorDividedByItsTrueScaleOnTheWholePositiveGermR2
namespace EMClassification.C30RSeatEnds
open Set Function Filter Topology Matrix Tod4 Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)


/-- We differentiate the physical time already registered on this same J,
not a model clock. The same unit-time, constant-radius line tests every tilt. -/
theorem the_genuine_density_normalized_comparison_clock_with_its_actual_log_radius_has_the_exact_tilted_native_row_and_takes_value_one_on_every_unit_time_tangent_of_zero_radial_speed
 {C M:Type*}[TopologicalSpace C][ChartedSpace Ω C](j:ℝ→ℝ×C→M)(time:M→ℝ)(up:Bool)
 (Γ:C→ℝ)(gc:Continuous Γ)(gp:∀y,0<Γ y)(Φ:C×ℝ→C)(gi:∀t y,Γ (Φ (y,t))=Γ y)
 (w:ℝ)(timeRead:∀u∈Ioo (0:ℝ) w,∀v y,time (j u (v,y))=orientedStationaryTime up (v+Γ y/u))
 (i:C)(ε:ℝ)(ep:0<ε)(z:E)(zp:0<axisRead 1 z)(angular:chargedGaussianAngleProjection z∈(chartAt Ω i).target)
 (inside:Γ ((chartAt Ω i).symm (chargedGaussianAngleProjection z))*(ε*axisRead 1 z)<w) (slope:ℝ):
 let X:=originalChargedScaledCorotatingEvent j i Γ Φ ε
 let σ:ℝ:=if up then 1 else -1
 let compare:=fun q:E=>ε*σ*time (X q)+slope*Real.log (ε*axisRead 1 q)
 let V:=axisRead 0+slope • ((axisRead 1 z)⁻¹ • axisRead 1)
 HasFDerivAt compare V z ∧
 chartPartial compare z=stationTime+slope • ((axisRead 1 z)⁻¹ • (fun k:Ix4=>axisRead 1 (eAxis k))) ∧
 ∀v:E,axisRead 0 v=1→axisRead 1 v=0→fderiv ℝ compare z v=1:=by
 intro X σ compare V
 have clk:((time∘X)=ᶠ[𝓝 z] fun q=>σ/ε*(axisRead 0 q)):=
   (the_clock_of_the_genuine_density_normalized_corotating_event_has_the_original_first_covector_at_scale_epsilon_with_no_angular_or_radial_error
     j time up Γ gc gp Φ gi w timeRead i ε ep z zp angular inside).1
 have pr:∀ᶠ q in 𝓝 z,0<axisRead 1 q:=(axisRead 1).continuous.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds zp)
 have germ:compare=ᶠ[𝓝 z] fun q:E=>axisRead 0 q+slope*(Real.log ε+Real.log (axisRead 1 q)):=by
   filter_upwards [clk,pr] with q h hp
   change time (X q)=σ/ε*axisRead 0 q at h
   dsimp only [compare];rw [h,Real.log_mul ep.ne' hp.ne']
   cases up <;>simp [σ] <;>field_simp [ep.ne'] <;>ring
 let l:=fun q:E=>Real.log (axisRead 1 q)
 have dl:HasFDerivAt l ((axisRead 1 z)⁻¹ • axisRead 1) z:=(Real.hasDerivAt_log zp.ne').comp_hasFDerivAt z (axisRead 1).hasFDerivAt
 have der:HasFDerivAt compare V z:=by
   apply HasFDerivAt.congr_of_eventuallyEq _ germ
   exact (axisRead 0).hasFDerivAt.add ((dl.const_add (Real.log ε)).const_smul slope)
 refine ⟨der,?_,?_⟩
 · funext k
   simp only [chartPartial,der.fderiv,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
   fin_cases k <;> simp [V,axisRead,stationTime,eAxis]
 · intro v tv rv
   rw [der.fderiv]
   simp [V,tv,rv]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_genuine_density_normalized_comparison_clock_with_its_actual_log_radius_has_the_exact_tilted_native_row_and_takes_value_one_on_every_unit_time_tangent_of_zero_radial_speed
