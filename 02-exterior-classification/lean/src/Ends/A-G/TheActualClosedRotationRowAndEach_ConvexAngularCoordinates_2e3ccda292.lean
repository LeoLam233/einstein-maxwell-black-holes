import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Analysis.Calculus.ContDiff.Operations
open Set Function Filter
open scoped ContDiff Topology
namespace EMClassification.C30RSeatEnds
noncomputable section
local notation "Y" => (ℝ×ℝ)
local notation "L" => (Y→L[ℝ]ℝ)

/-- A real native two-coordinate row has an honest scalar primitive on the
given convex room. Checking just the two physical cross entries suffices. -/
theorem one_closed_smooth_covector_row_has_a_single_smooth_primitive_throughout_its_original_open_convex_angular_room
 (U:Set Y)(op:IsOpen U)(conv:Convex ℝ U)(w:Y→L)(ws:ContDiffOn ℝ ∞ w U)
 (cross:∀y∈U, fderiv ℝ (fun z=>w z (0,1)) y (1,0)=fderiv ℝ (fun z=>w z (1,0)) y (0,1)):
 ∃f:Y→ℝ,ContDiffOn ℝ ∞ f U ∧ ∀y∈U,HasFDerivAt f (w y) y:=by
 have diff:DifferentiableOn ℝ w U:=ws.differentiableOn (by simp)
 have sym(y:Y)(hy:y∈U)(u v:Y):fderiv ℝ w y u v=fderiv ℝ w y v u:=by
   let K:=fderiv ℝ w y
   let p:Y:=(1,0);let q:Y:=(0,1)
   have d:DifferentiableAt ℝ w y:=(ws.contDiffAt (op.mem_nhds hy)).differentiableAt (by simp)
   have ev(b s:Y):fderiv ℝ (fun z=>w z b) y s=K s b:=by
     let ev:=ContinuousLinearMap.apply ℝ ℝ b
     have eq:HasFDerivAt (fun z=>w z b) (ev.comp K) y:=ev.hasFDerivAt.comp y d.hasFDerivAt
     rw [eq.fderiv];rfl
   have off:K p q=K q p:=(ev q p).symm.trans ((cross y hy).trans (ev p q))
   have decomp(a:Y):a.1 • p+a.2 • q=a:=by ext <;>simp [p,q]
   let B: Y→Y→ℝ:=fun a b=>K (a.1 • p+a.2 • q) (b.1 • p+b.2 • q)
   have e(a b:Y):K a b=B a b:=by dsimp only [B];rw [decomp,decomp]
   change K u v=K v u
   rw [e u v,e v u];dsimp only [B]
   simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
   rw [off];ring
 obtain ⟨f,val⟩:=conv.exists_forall_hasFDerivAt_of_fderiv_symmetric op diff sym
 refine ⟨f,(contDiffOn_infty_iff_fderiv_of_isOpen op).2 ⟨fun y hy=>(val y hy).differentiableAt.differentiableWithinAt,?_⟩,val⟩
 exact ws.congr (fun y hy=>(val y hy).fderiv)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.one_closed_smooth_covector_row_has_a_single_smooth_primitive_throughout_its_original_open_convex_angular_room
