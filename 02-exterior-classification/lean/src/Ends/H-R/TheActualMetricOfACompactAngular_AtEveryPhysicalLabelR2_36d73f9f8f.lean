import C30RSeatEndsTheActualSmoothAngularDriftOnOneCompactPhysicalLabelHasAUniqueCompleteJointlySmoothFlowFromItsOwnLocalLaunchWindowsR3
open Set Function Filter
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
local notation "RT" => 𝓘(ℝ,ℝ)
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C][IsManifold PC ∞ C]

/-- The group law transports the actual first-variation identity at the
origin of time to every time, including arbitrary large corotations. -/
theorem the_full_smooth_material_action_preserves_its_own_original_screen_on_all_tangent_legs_from_the_time_zero_Killing_identity_on_each_genuine_room
 (φ:C×ℝ→C)(sm:ContMDiff (ModelWithCorners.prod PC RT) PC ∞ φ)
 (init:∀x,φ (x,0)=x)(grp:∀x s t,φ (x,s+t)=φ (φ (x,s),t))
 (G:(x:C)→TangentSpace PC x→TangentSpace PC x→ℝ):
 let f:=fun (t:ℝ)(x:C)=>φ (x,t)
 let k:=fun (x:C)(u v:TangentSpace PC x)(t:ℝ)=>G (f t x) (mfderiv PC PC (f t) x u) (mfderiv PC PC (f t) x v)
 (∀x u v,HasDerivAt (k x u v) 0 0)→∀t x u v,k x u v t=G x u v:=by
 intro f k h
 have diff(t:ℝ):ContMDiff PC PC ∞ (f t):=sm.comp (contMDiff_id.prodMk contMDiff_const)
 have shift(x:C)(u v:TangentSpace PC x)(s t:ℝ):
     k x u v (s+t)=k (f s x) (mfderiv PC PC (f s) x u) (mfderiv PC PC (f s) x v) t:=by
   have eq:f (s+t)=f t ∘ f s:=funext (fun z=>grp z s t)
   dsimp only [k]
   rw [eq]
   have c:=mfderiv_comp (I:=PC) (I':=PC) (I'':=PC) (f:=f s) (g:=f t) x
     ((diff t (f s x)).mdifferentiableAt (by simp)) ((diff s x).mdifferentiableAt (by simp))
   rw [c];rfl
 intro t x u v
 have der(s:ℝ):HasDerivAt (k x u v) 0 s:=by
   let q:=f s x;let a:=mfderiv PC PC (f s) x u;let b:=mfderiv PC PC (f s) x v
   have h₀:HasDerivAt (k q a b) 0 (s-s):=by rw [sub_self];exact h q a b
   have raw:=HasDerivAt.comp (h:=fun z:ℝ=>z-s) (h₂:=k q a b) s h₀ ((hasDerivAt_id' s).sub_const s)
   have eq:(k q a b) ∘ (fun z:ℝ=>z-s)=k x u v:=by
     funext z;change k q a b (z-s)=k x u v z
     exact (shift x u v s (z-s)).symm.trans (congrArg (k x u v) (show s+(z-s)=z by ring))
   rw [eq] at raw
   simpa only [mul_one] using raw
 have eq:=is_const_of_deriv_eq_zero (fun s=>(der s).differentiableAt) (fun s=>(der s).deriv) t 0
 have f0:f 0=id:=funext init
 calc
  _=k x u v 0:=eq
  _=G x u v:=by dsimp only [k];rw [f0,mfderiv_id];rfl
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_full_smooth_material_action_preserves_its_own_original_screen_on_all_tangent_legs_from_the_time_zero_Killing_identity_on_each_genuine_room
