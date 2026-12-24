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

/-- Each physical stationary angular motion transports the actual ODE.
Uniqueness over the entire time axis gives commutation, with no assumption
of already aligned circle parameters or an angular coordinate at a pole. -/
theorem the_genuine_stationary_angular_map_preserving_the_same_material_velocity_commutes_at_all_times_with_its_true_angular_drift_flow
 (W:(x:C)→TangentSpace PC x)(ws:ContMDiff PC (ModelWithCorners.prod PC PC) 1 (fun y=>(⟨y,W y⟩:TangentBundle PC C)))
 (Φ:C×ℝ→C)(start:∀x,Φ (x,0)=x)(curve:∀x,IsMIntegralCurve (fun t:ℝ=>Φ (x,t)) W)
 (P:C→C)(ps:ContMDiff PC PC 1 P)(pres:∀x,mfderiv PC PC P x (W x)=W (P x)):
 ∀x t,P (Φ (x,t))=Φ (P x,t):=by
 intro x
 let η:=fun t:ℝ=>P (Φ (x,t))
 have actual:IsMIntegralCurve η W:=by
   intro t
   have d:=((ps (Φ (x,t))).mdifferentiableAt (by simp)).hasMFDerivAt.comp t (curve x t)
   have eq: (mfderiv PC PC P (Φ (x,t))).comp ((1:ℝ→L[ℝ]ℝ).smulRight (W (Φ (x,t))))=(1:ℝ→L[ℝ]ℝ).smulRight (W (P (Φ (x,t)))):=by
     apply ContinuousLinearMap.ext;intro a
     change mfderiv PC PC P (Φ (x,t)) (a • W (Φ (x,t)))=a • W (P (Φ (x,t)))
     rw [map_smul,pres]
   rw [←eq]
   exact d
 have at0:η 0=Φ (P x,0):=by simp [η,start]
 have same:=isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀:=0) ws actual (curve (P x)) at0
 exact congrFun same
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_genuine_stationary_angular_map_preserving_the_same_material_velocity_commutes_at_all_times_with_its_true_angular_drift_flow
