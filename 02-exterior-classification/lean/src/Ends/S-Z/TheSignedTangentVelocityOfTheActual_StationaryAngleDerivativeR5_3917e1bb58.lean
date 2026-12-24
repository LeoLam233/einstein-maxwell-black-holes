import C30RTod5TheOneSignedOriginalAngularActionWritesItsTrueTimeColumnInAnyOneActualFixedCapAngleR3
namespace EMClassification.Tod4
open Set Filter Function Topology Metric TopologicalSpace ContinuousLinearMap C30RSeatEnds
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold PC ∞ C]


theorem the_true_same_cap_Y_read_in_the_actual_end_angle_is_the_signed_original_stationary_scalar_time_derivative_in_that_one_receiving_chart
 (X:C30RTod5FixedNativePhysicalTerminalCapAngles C)(P:StationaryFlow C)(σ:ℝ)
 (ps:ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×C=>P.eval z.1 z.2))
 (xY:∀y,X.Y y=σ • mfderiv RModel PC (fun t=>P.eval t y) 0 (1:ℝ))
 (e:OpenPartialHomeomorph C Ω)(es:ContMDiffOn PC PC ∞ e e.source)
 (y:C)(h:y∈e.source):
 mfderiv PC PC e y (X.Y y)=σ • deriv (fun v:ℝ=>e (P.eval v y)) 0:=by
 have pt:MDifferentiableAt RModel PC (fun v:ℝ=>P.eval v y) 0:=
   (ps.comp (contMDiff_id.prodMk (contMDiff_const (c:=y)))).contMDiffAt.mdifferentiableAt (by simp)
 have et:MDifferentiableAt PC PC e (P.eval 0 y):=by
   rw [P.zero];exact (es.contMDiffAt (e.open_source.mem_nhds h)).mdifferentiableAt (by simp)
 have c:=mfderiv_comp_apply (I:=RModel) (I':=PC) (I'':=PC) 0 et pt (1:ℝ)
 rw [P.zero,mfderiv_eq_fderiv] at c
 let v:Ω:=mfderiv RModel PC (fun t:ℝ=>P.eval t y) 0 (1:ℝ)
 let d:Ω→L[ℝ]Ω:=mfderiv PC PC e y
 have atZero:d v=deriv (fun t:ℝ=>e (P.eval t y)) 0:=by
   change d v=(fderiv ℝ (fun t:ℝ=>e (P.eval t y)) 0) 1
   exact c.symm
 have sx:d (σ • v)=σ • d v:=d.map_smul σ v
 exact (congrArg d (xY y)).trans (sx.trans (congrArg (fun w:Ω=>σ • w) atZero))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.the_true_same_cap_Y_read_in_the_actual_end_angle_is_the_signed_original_stationary_scalar_time_derivative_in_that_one_receiving_chart
