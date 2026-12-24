import C30RTod5OneGenuinePositiveAngularDensityAndItsActualPublishedFlowDefineOneExactGlobalLogCorotatingChangeOfCoordinates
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

theorem c30rTod5_the_density_log_corotating_end_relabel_and_its_actual_inverse_are_both_smooth
    {E V C:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][TopologicalSpace V]
    [TopologicalSpace C][ChartedSpace V C] (I:ModelWithCorners ℝ E V) [IsManifold I ∞ C]
    (Γ:C→ℝ)(gs:ContMDiff I 𝓘(ℝ,ℝ) ∞ Γ)(gp:∀y,0<Γ y)
    (P:ℝ→C→C)(ps:ContMDiff (𝓘(ℝ,ℝ).prod I) I ∞ (fun z:ℝ×C=>P z.1 z.2))
    (zero:∀y,P 0 y=y)(add:∀s t y,P (s+t) y=P s (P t y))(inv:∀s y,Γ (P s y)=Γ y):
    let F:=c30rTod5ActualDegenerateLogCorotatingHomeomorph Γ gs.continuous gp P ps.continuous zero add inv
    let J:=𝓘(ℝ,ℝ).prod I
    ContMDiff J J ∞ F ∧ ContMDiff J J ∞ F.symm := by
  intro F J
  let g:=Real.log∘Γ
  let b:=fun z:ℝ×C=>z.1+g z.2
  have gs':ContMDiff I 𝓘(ℝ,ℝ) ∞ g:=by
    intro y
    have f:ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ Real.log (Γ y):=
      contMDiffAt_iff_contDiffAt.mpr (Real.contDiffAt_log.mpr (gp y).ne')
    exact f.comp y gs.contMDiffAt
  have s₁:ContMDiff J 𝓘(ℝ,ℝ) ∞ (@Prod.fst ℝ C):=contMDiff_fst
  have s₂:ContMDiff J I ∞ (@Prod.snd ℝ C):=contMDiff_snd
  have bs:ContMDiff J 𝓘(ℝ,ℝ) ∞ b:=s₁.add (gs'.comp s₂)
  have negS:ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (fun t:ℝ=>-t):=contDiff_neg.contMDiff
  have left:ContMDiff J J ∞ (fun z:ℝ×C=>(b z,P (-b z) z.2)):=
    bs.prodMk (ps.comp ((negS.comp bs).prodMk s₂))
  have right:ContMDiff J J ∞ (fun z:ℝ×C=>(z.1-g z.2,P z.1 z.2)):=by
    have rr:ContMDiff J 𝓘(ℝ,ℝ) ∞ (fun z:ℝ×C=>z.1+ -(g z.2)):=s₁.add (negS.comp (gs'.comp s₂))
    have rr':ContMDiff J 𝓘(ℝ,ℝ) ∞ (fun z:ℝ×C=>z.1-g z.2):=by simpa only [sub_eq_add_neg] using rr
    exact rr'.prodMk ps
  exact ⟨left,right⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_density_log_corotating_end_relabel_and_its_actual_inverse_are_both_smooth