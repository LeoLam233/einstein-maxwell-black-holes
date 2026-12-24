import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- An actual stationary orbit's old log radius s and old angle y are
relabelled by the positive physical density on the same angle, never by
a different end. For r=e^{-s}, the new depth is -log(r/Γ(y)).
The new angle is co-rotating at log(r/Γ(y)). -/
def c30rTod5ActualDegenerateLogCorotatingHomeomorph
    {C:Type*}[TopologicalSpace C]
    (Γ:C→ℝ)(gc:Continuous Γ)(gp:∀y,0<Γ y)
    (P:ℝ→C→C)(ps:Continuous (fun z:ℝ×C=>P z.1 z.2))
    (zero:∀y,P 0 y=y)(add:∀s t y,P (s+t) y=P s (P t y))(inv:∀s y,Γ (P s y)=Γ y):
    (ℝ×C)≃ₜ(ℝ×C) := by
  let g:=Real.log∘Γ
  have gC:Continuous g:=gc.log (fun y=>(gp y).ne')
  let b:=fun z:ℝ×C=>z.1+g z.2
  let F:=fun z:ℝ×C=>(b z,P (-b z) z.2)
  let B:=fun z:ℝ×C=>(z.1-g z.2,P z.1 z.2)
  have bC:Continuous b:=continuous_fst.add (gC.comp continuous_snd)
  refine ⟨⟨F,B,?_,?_⟩,bC.prodMk (ps.comp (bC.neg.prodMk continuous_snd)),
    (continuous_fst.sub (gC.comp continuous_snd)).prodMk ps⟩
  · intro z
    have π:g (P (-b z) z.2)=g z.2:=congrArg Real.log (inv (-b z) z.2)
    change (b z-g (P (-b z) z.2),P (b z) (P (-b z) z.2))=(z.1,z.2)
    rw [π,←add,add_neg_cancel,zero]
    exact Prod.ext (add_sub_cancel_right _ _) rfl
  · intro z
    have π:g (P z.1 z.2)=g z.2:=congrArg Real.log (inv z.1 z.2)
    have h:b (B z)=z.1:=by change z.1-g z.2+g (P z.1 z.2)=z.1;rw [π,sub_add_cancel]
    change (b (B z),P (-b (B z)) (P z.1 z.2))=(z.1,z.2)
    rw [h,←add,neg_add_cancel,zero]


end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5ActualDegenerateLogCorotatingHomeomorph