import C30RSeatEndsTheActualNormalizedAnnularMaterialWriterOfTheChargedEndIsExactlyItsOriginalScaledGaussianWriterInEveryGenuineReceivingChartAfterOneBoundedCorotatingPhaseR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Tod4 Tod3.ChartCovariance Tod3.StationaryPrimitive Tod3.StationaryRicci
open scoped Topology Manifold
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)

/-- Neither the physical radius nor the angular position is refitted.
The point in the scaled chart is always (time=0, radius=1, angle=e(y)). -/
theorem the_registered_clock_zero_event_of_this_same_extreme_end_is_the_actual_physical_scaled_writer_at_its_unit_radial_ratio
 {M C:Type*}[TopologicalSpace C][ChartedSpace Ω C]
 (j:ℝ→ℝ×C→M)(Γ:C→ℝ)(Φ:C×ℝ→C)(inv:∀s y,Γ (Φ (y,s))=Γ y)
 (write:ℝ→C→M)(cut:∀s y,write s y=j (Γ y*Real.exp (-s)) (-Real.exp s,Φ (y,s)))
 (i y:C)(live:y∈(chartAt Ω i).source)(ε:ℝ)(ep:0<ε):
 let v:=originalChargedNativePhaseVector (0,1,(chartAt Ω i) y)
 originalChargedScaledCorotatingEvent j i Γ Φ ε v=write (-Real.log ε) y ∧
 axisRead 0 v=0 ∧ axisRead 1 v=1 ∧ chargedGaussianAngleProjection v=(chartAt Ω i) y:=by
 intro v
 let e:=chartAt Ω i
 have tz:axisRead 0 v=0:=by simp [v,originalChargedNativePhaseVector,chargedGaussianAngleInjection,axisRead,eAxis]
 have rz:axisRead 1 v=1:=by simp [v,originalChargedNativePhaseVector,chargedGaussianAngleInjection,axisRead,eAxis]
 have ang:chargedGaussianAngleProjection v=e y:=by ext <;>simp [v,e,originalChargedNativePhaseVector,chargedGaussianAngleInjection,chargedGaussianAngleProjection,axisRead,eAxis]
 refine ⟨?_,tz,rz,ang⟩
 change j (Γ (Φ (e.symm (chargedGaussianAngleProjection v),-Real.log (ε*axisRead 1 v)))*(ε*axisRead 1 v))
  (axisRead 0 v/ε-1/(ε*axisRead 1 v),Φ (e.symm (chargedGaussianAngleProjection v),-Real.log (ε*axisRead 1 v)))=_
 rw [cut,tz,rz,ang,e.left_inv live,mul_one,inv]
 simp [Real.exp_neg,Real.exp_log ep,one_div]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_registered_clock_zero_event_of_this_same_extreme_end_is_the_actual_physical_scaled_writer_at_its_unit_radial_ratio
