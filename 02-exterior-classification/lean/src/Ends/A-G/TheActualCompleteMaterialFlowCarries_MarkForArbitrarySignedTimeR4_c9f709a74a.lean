import C30RSeatEndsTheActualSmoothAngularDriftOnOneCompactPhysicalLabelHasAUniqueCompleteJointlySmoothFlowFromItsOwnLocalLaunchWindowsR3
open Set Function Filter
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
local notation "RT" => 𝓘(ℝ,ℝ)
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C][IsManifold PC ∞ C][T2Space C]

/-- Differentiating the actual group law at zero on both sides transports the
same vector W at the fixed and at the moving mark; the two sides can be in
different physical angle rooms. -/
theorem the_actual_global_material_flow_transports_its_own_material_velocity_by_its_true_spatial_derivative
 (W:(x:C)→TangentSpace PC x)(Φ:C×ℝ→C)(sm:ContMDiff (ModelWithCorners.prod PC RT) PC ∞ Φ)
 (start:∀x,Φ (x,0)=x)(curves:∀x,IsMIntegralCurve (fun s=>Φ (x,s)) W)
 (grp:∀x s t,Φ (x,s+t)=Φ (Φ (x,s),t)) (t:ℝ)(x:C):
 mfderiv PC PC (fun z=>Φ (z,t)) x (W x)=W (Φ (x,t)):=by
 let f:=fun (t:ℝ)(z:C)=>Φ (z,t)
 let c:=fun (z:C)(s:ℝ)=>Φ (z,s)
 have smooth:ContMDiff PC PC ∞ (f t):=sm.comp (contMDiff_id.prodMk contMDiff_const)
 have zero:c x 0=x:=start x
 have cr:HasMFDerivAt RT PC (c x) 0 ((1:ℝ→L[ℝ]ℝ).smulRight (W (c x 0))):=curves x 0
 have H:=((smooth (c x 0)).mdifferentiableAt (by simp)).hasMFDerivAt.comp 0 cr
 have eq:f t ∘ c x=c (f t x):=by
   funext u;change Φ (Φ (x,u),t)=Φ (Φ (x,t),u)
   rw [←grp,←grp,add_comm u t]
 rw [eq] at H
 have H':=curves (f t x) 0
 have eql:=hasMFDerivAt_unique (I:=RT) (I':=PC) (f:=c (f t x)) H H'
 have val:=DFunLike.congr_fun eql (1:ℝ)
 change mfderiv PC PC (f t) (c x 0) ((1:ℝ) • W (c x 0)) = (1:ℝ) • W (c (f t x) 0) at val
 rw [one_smul,one_smul] at val
 change mfderiv PC PC (f t) (Φ (x,0)) (W (Φ (x,0)))=W (Φ (f t x,0)) at val
 rw [start x,start (f t x)] at val
 exact val
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_global_material_flow_transports_its_own_material_velocity_by_its_true_spatial_derivative
