import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Basis.VectorSpace
open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification.C30RSeatEnds
noncomputable section
variable {E V W:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]
  [NormedAddCommGroup V][NormedSpace ℝ V][FiniteDimensional ℝ V]
  [NormedAddCommGroup W][NormedSpace ℝ W]

/-- A written angular immersion has a smooth coordinate reader in a genuine
ambient neighborhood of its point. It needs no identification of the two
charts used by the local Gaussian seat and by the original angular measure. -/
theorem the_true_native_chart_of_a_positive_physical_screen_is_smoothly_read_from_the_immersion_of_that_same_angular_room
    (q:E→V)(x:E)(smooth:ContDiffAt ℝ ∞ q x)(inj:Injective (fderiv ℝ q x)):
    ∃read:V→E,ContDiffAt ℝ ∞ read (q x) ∧ ∀ᶠ y in 𝓝 x,read (q y)=y:=by
  classical
  let A:=fderiv ℝ q x
  obtain ⟨B,left⟩:=LinearMap.exists_leftInverse_of_injective A.toLinearMap (LinearMap.ker_eq_bot.mpr inj)
  let L:V→L[ℝ]E:=B.toContinuousLinearMap
  let c:E→E:=L∘q
  have sm:ContDiffAt ℝ ∞ c x:=L.contDiff.contDiffAt.comp x smooth
  have lin:L.comp A=(ContinuousLinearEquiv.refl ℝ E).toContinuousLinearMap:=by
    ext u
    exact congrArg (fun m:E→ₗ[ℝ]E=>m u) left
  have regular:HasFDerivAt c (ContinuousLinearEquiv.refl ℝ E).toContinuousLinearMap x:=by
    rw [←lin]
    exact L.hasFDerivAt.comp x (smooth.differentiableAt (by simp)).hasFDerivAt
  let p:=sm.toOpenPartialHomeomorph c regular (by simp)
  have hx:x∈p.source:=sm.mem_toOpenPartialHomeomorph_source regular (by simp)
  have si:ContDiffAt ℝ ∞ p.symm (c x):=sm.to_localInverse regular (by simp)
  exact ⟨(fun v:V=>p.symm (L v)),si.comp (q x) L.contDiff.contDiffAt,(p.open_source.eventually_mem hx).mono (fun y hy=>p.left_inv hy)⟩

/-- Recognize the *same* native angular labels using the true physical
screen map rather than identifying two smooth structures by topology. -/
theorem two_angular_readers_of_the_same_immersed_physical_screen_have_a_smooth_transition_from_their_actual_common_image
    (q:E→V)(x:E)(smooth:ContDiffAt ℝ ∞ q x)(inj:Injective (fderiv ℝ q x))
    (u:W→E)(w:W)(hit:u w=x)(uc:ContinuousAt u w)(paid:ContDiffAt ℝ ∞ (q∘u) w):
    ContDiffAt ℝ ∞ u w:=by
  obtain ⟨read,ds,eq⟩:=the_true_native_chart_of_a_positive_physical_screen_is_smoothly_read_from_the_immersion_of_that_same_angular_room q x smooth inj
  have atRead:ContDiffAt ℝ ∞ read ((q∘u) w):=by simpa only [Function.comp_apply,hit] using ds
  have eq':u=ᶠ[𝓝 w] read∘(q∘u):=by
    have moved:∀ᶠ y in 𝓝 w,read (q (u y))=u y:=uc.tendsto.eventually (hit.symm ▸ eq)
    exact moved.mono (fun _ h=>h.symm)
  exact (atRead.comp w paid).congr_of_eventuallyEq eq'
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_native_chart_of_a_positive_physical_screen_is_smoothly_read_from_the_immersion_of_that_same_angular_room
#print axioms EMClassification.C30RSeatEnds.two_angular_readers_of_the_same_immersed_physical_screen_have_a_smooth_transition_from_their_actual_common_image
