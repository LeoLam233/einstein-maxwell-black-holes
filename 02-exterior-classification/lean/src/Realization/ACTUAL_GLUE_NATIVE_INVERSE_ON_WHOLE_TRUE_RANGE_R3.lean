import TOD2_REALIZATION_ACTUAL_SMOOTH_OPEN_EMBEDDING_TANGENT_EQUIV_R3
import INPUT_FOUNDATION

/-! Use the actual inverse of each installed open physical domain on
its whole open image. It agrees locally with the inverse of the
real written charts and carries the exact tangent inverse. -/
namespace EMClassification.ConverseGlue
open Set Function Filter Topology
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
local notation "E" => SpaceTimeModel
variable {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace E X] [ChartedSpace E Y] [IsManifold STModel ∞ X] [IsManifold STModel ∞ Y]

theorem original_actual_installed_inverse_on_full_exact_range
    (f:X→Y) (h:IsOpenEmbedding f) [Nonempty X]
    (A:∀x,installedOpenChart («E» := E) f h x∈atlas E Y) :
    let g:=Function.invFun f
    (∀x,g (f x)=x)∧(∀y∈range f,f (g y)=y)∧
    (∀x,MDifferentiableAt STModel STModel f x)∧
    ContMDiffOn STModel STModel ∞ g (range f)∧
    (∀x,∀u:TVec (f x),mfderiv STModel STModel f x (mfderiv STModel STModel g (f x) u)=u) := by
  intro g
  have inv : ∀x,g (f x)=x:=Function.leftInverse_invFun h.injective
  have rinv (y:Y) (W:y∈range f):f (g y)=y := by
    obtain ⟨x,rfl⟩:=W
    rw [inv]
  have df (x:X) : MDifferentiableAt STModel STModel f x :=
    (original_installed_actual_smooth_inclusion_and_local_inverse («E» := E) f h x (A x)).1.mdifferentiableAt (by simp)
  have smooth (x:X) : ContMDiffAt STModel STModel ∞ g (f x) := by
    let R:=(chartAt E x).symm∘installedOpenChart («E» := E) f h x
    obtain ⟨_,M,_,_,RI⟩:=original_installed_actual_smooth_inclusion_and_local_inverse («E» := E) f h x (A x)
    apply M.congr_of_eventuallyEq
    apply RI.mono
    intro y H
    change f (R y)=y at H
    exact (congrArg g H.symm).trans (inv (R y))
  refine ⟨inv,rinv,df,?_ ,?_⟩
  · rintro y ⟨x,rfl⟩
    exact (smooth x).contMDiffWithinAt
  · intro x u
    have q : g (f x)=x := inv x
    have dx : MDifferentiableAt STModel STModel g (f x) :=
      (smooth x).mdifferentiableAt (by simp)
    have D := mfderiv_comp_apply_of_eq (f x) (df x) dx q u
    have H : (f∘g)=ᶠ[𝓝 (f x)] id :=
      (h.isOpen_range.eventually_mem (mem_range_self x)).mono (fun y hy=>rinv y hy)
    have H' : (show E→L[ℝ]E from mfderiv STModel STModel (f∘g) (f x))=ContinuousLinearMap.id ℝ E := by
      have L := H.mfderiv_eq (I:=STModel) (I':=STModel)
      exact L.trans (mfderiv_id (I:=STModel) (x:=f x))
    exact D.symm.trans (congrArg (fun B:E→L[ℝ]E=>B u) H')

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_actual_installed_inverse_on_full_exact_range
