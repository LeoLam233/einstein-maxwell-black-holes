import C30RSeatEndsTheActualSmoothAngularDriftOnOneCompactPhysicalLabelHasAUniqueCompleteJointlySmoothFlowFromItsOwnLocalLaunchWindowsR3
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
open Set Function Filter
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "Y" => (ℝ×ℝ)
local notation "T" => (ℝ×Y)
local notation "PC" => 𝓘(ℝ,Y)
local notation "RT" => 𝓘(ℝ,ℝ)
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C][IsManifold PC ∞ C]

/-- These are actual time and material derivatives in different genuine launch and
receiver charts on C at possibly very long flow times. The angular action can move the measured point: it is never
assumed to fix the chart or to have a trivial first jet. -/
theorem the_genuine_all_time_drift_flow_read_in_distinct_source_and_target_angular_charts_has_its_exact_time_velocity_and_true_transported_spatial_columns
 (W:(x:C)→TangentSpace PC x)(Φ:C×ℝ→C)(sm:ContMDiff (ModelWithCorners.prod PC RT) PC ∞ Φ)
 (ic:∀x,IsMIntegralCurve (fun s:ℝ=>Φ (x,s)) W)(i k:C):
 let e:=chartAt Y i;let c:=chartAt Y k;let f:=fun (t:ℝ)(x:C)=>Φ (x,t)
 let φ:=fun q:T=>c (Φ (e.symm q.2,q.1))
 ∀p:T,p.2∈e.target→f p.1 (e.symm p.2)∈c.source→
 ContDiffAt ℝ ∞ φ p ∧
 fderiv ℝ φ p (1,0)=mfderiv PC PC c (f p.1 (e.symm p.2)) (W (f p.1 (e.symm p.2))) ∧
 ∀(x:C),x∈e.source→e x=p.2→∀(v:TangentSpace PC x),
 fderiv ℝ φ p (0,mfderiv PC PC e x v)=mfderiv PC PC c (f p.1 x) (mfderiv PC PC (f p.1) x v):=by
 intro e c f φ p ht hs
 have inv:ContMDiffAt PC PC ∞ e.symm p.2:=(contMDiffOn_chart_symm (I:=PC) (x:=i)).contMDiffAt (e.open_target.mem_nhds ht)
 have csm (x:C)(hx:x∈e.source):ContMDiffAt PC PC ∞ e x:=(contMDiffOn_chart (I:=PC) (x:=i)).contMDiffAt (e.open_source.mem_nhds hx)
 have ccur (x:C)(hx:x∈c.source):ContMDiffAt PC PC ∞ c x:=(contMDiffOn_chart (I:=PC) (x:=k)).contMDiffAt (c.open_source.mem_nhds hx)
 have fst:ContMDiffAt 𝓘(ℝ,T) RT ∞ (Prod.fst:T→ℝ) p:=contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst
 have snd:ContMDiffAt 𝓘(ℝ,T) PC ∞ (Prod.snd:T→Y) p:=contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
 let b:=fun q:T=>(e.symm q.2,q.1)
 have bb:ContMDiffAt 𝓘(ℝ,T) (ModelWithCorners.prod PC RT) ∞ b p:=(ContMDiffAt.comp (f:=Prod.snd) (g:=(e.symm:Y→C)) p inv snd).prodMk fst
 have bφ:ContMDiffAt 𝓘(ℝ,T) PC ∞ (Φ ∘ b) p:=ContMDiffAt.comp (f:=b) (g:=Φ) p (sm _) bb
 have ss:ContDiffAt ℝ ∞ φ p:=contMDiffAt_iff_contDiffAt.mp (ContMDiffAt.comp (f:=Φ ∘ b) (g:=(c:C→Y)) p (ccur _ hs) bφ)
 have d:HasFDerivAt φ (fderiv ℝ φ p) p:=(ss.differentiableAt (by simp)).hasFDerivAt
 refine ⟨ss,?_,?_⟩
 · let x:=e.symm p.2
   have time:HasDerivAt (fun s:ℝ=>(s,p.2)) ((1:ℝ),(0:Y)) p.1:=(hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
   have h:HasDerivAt (fun s:ℝ=>φ (s,p.2)) (fderiv ℝ φ p (1,0)) p.1:=d.comp_hasDerivAt_of_eq p.1 time rfl
   have m:=((ccur _ hs).mdifferentiableAt (by simp)).hasMFDerivAt.comp p.1 (ic x p.1)
   have deriv:=(hasMFDerivAt_iff_hasFDerivAt.mp m).hasDerivAt
   have one:((1:ℝ→L[ℝ]ℝ).smulRight (W (f p.1 x))) 1=W (f p.1 x):=show (1:ℝ) • _=_ from one_smul _ _
   change HasDerivAt (fun s:ℝ=>φ (s,p.2)) (mfderiv PC PC c (f p.1 x) (((1:ℝ→L[ℝ]ℝ).smulRight (W (f p.1 x))) 1)) p.1 at deriv
   rw [one] at deriv
   exact h.unique deriv
 · intro x sx base v
   let K: Y→L[ℝ]T := (0:Y→L[ℝ]ℝ).prod (ContinuousLinearMap.id ℝ Y)
   let h:=fun y:Y=>φ (p.1,y)
   have embed:HasFDerivAt (fun y:Y=>(p.1,y)) K (e x):=(hasFDerivAt_const p.1 (e x)).prodMk (hasFDerivAt_id (e x))
   have pe:(p.1,e x)=p:=by rw [base]
   have atp:HasFDerivAt φ (fderiv ℝ φ p) (p.1,e x):=pe.symm ▸ d
   have hd:HasFDerivAt h ((fderiv ℝ φ p).comp K) (e x):=atp.comp (e x) embed
   have past:e.symm p.2=x:=by rw [←base];exact e.left_inv sx
   have fy:f p.1 x∈c.source:=past ▸ hs
   have time:ContMDiff PC PC ∞ (f p.1):=sm.comp (contMDiff_id.prodMk contMDiff_const)
   have same:h ∘ (e:C→Y)=ᶠ[𝓝 x] (c:C→Y) ∘ (f p.1):=by
     filter_upwards [e.open_source.mem_nhds sx] with u hu
     exact congrArg (fun q:C=>c (f p.1 q)) (e.left_inv hu)
   have dL:=mfderiv_comp_apply (I:=PC) (I':=PC) (I'':=PC) (f:=(e:C→Y)) (g:=h) x (hasMFDerivAt_iff_hasFDerivAt.mpr hd).mdifferentiableAt ((csm _ sx).mdifferentiableAt (by simp)) v
   have dR:=mfderiv_comp_apply (I:=PC) (I':=PC) (I'':=PC) (f:=f p.1) (g:=(c:C→Y)) x ((ccur _ fy).mdifferentiableAt (by simp)) ((time x).mdifferentiableAt (by simp)) v
   have equal:=dL.symm.trans ((DFunLike.congr_fun (same.mfderiv_eq (I:=PC) (I':=PC)) v).trans dR)
   rw [mfderiv_eq_fderiv,hd.fderiv] at equal
   exact equal
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_genuine_all_time_drift_flow_read_in_distinct_source_and_target_angular_charts_has_its_exact_time_velocity_and_true_transported_spatial_columns
