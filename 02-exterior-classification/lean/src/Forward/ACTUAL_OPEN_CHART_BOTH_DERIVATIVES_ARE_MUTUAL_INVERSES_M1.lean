import TOD2_REALIZATION_ACTUAL_CARTESIAN_BOTH_MANIFOLD_DERIVATIVES_ARE_RECIPROCAL
import DOC_ACTUAL_PROPER_FREE_ACTION_R2

/-! Both derivatives of the actual identification diffeomorphism.
No separately posited Jacobian, orthonormal basis, or trivialization. -/
namespace EMClassification.ConverseGlue
open Set Function Filter Topology
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
variable {M:Type*} [TopologicalSpace M] [ChartedSpace E M]

theorem actual_marked_open_chartDiffeo_both_same_derivative_inverses
    (D:Set M) (U:Set E) (d:IsOpen D) (o:IsOpen U) (c:ChartDiffeo D U) (x:M) (X:x∈D) :
    let J:E→L[ℝ]E:=mfderiv STModel STModel c.toFun x
    let K:E→L[ℝ]E:=mfderiv STModel STModel c.invFun (c.toFun x)
    LeftInverse K J ∧ RightInverse K J ∧ Bijective J := by
  intro J K
  have a:MDifferentiableAt STModel STModel c.toFun x:=
    (c.smooth.contMDiffAt (d.mem_nhds X)).mdifferentiableAt (by simp)
  have y:=c.mapsTo X
  have b:MDifferentiableAt STModel STModel c.invFun (c.toFun x):=
    (c.inv_smooth.contMDiffAt (o.mem_nhds y)).mdifferentiableAt (by simp)
  have e:c.invFun∘c.toFun=ᶠ[𝓝 x] id:=(d.eventually_mem X).mono fun _ z=>c.left_inv z
  have q:c.toFun∘c.invFun=ᶠ[𝓝 (c.toFun x)] id:=(o.eventually_mem y).mono fun _ z=>c.right_inv z
  have l:LeftInverse K J:=by
    intro v
    have t:=mfderiv_comp_apply x b a v
    have r:mfderiv STModel STModel (c.invFun∘c.toFun) x=ContinuousLinearMap.id ℝ E:=
      (e.mfderiv_eq (I:=STModel) (I':=STModel)).trans (mfderiv_id (I:=STModel) (x:=x))
    exact t.symm.trans (congrArg (fun h:E→L[ℝ]E=>h v) r)
  have r:RightInverse K J:=by
    intro v
    have t:=mfderiv_comp_apply_of_eq (c.toFun x) a b (c.left_inv X) v
    have s:mfderiv STModel STModel (c.toFun∘c.invFun) (c.toFun x)=ContinuousLinearMap.id ℝ E:=
      (q.mfderiv_eq (I:=STModel) (I':=STModel)).trans (mfderiv_id (I:=STModel) (x:=c.toFun x))
    exact t.symm.trans (congrArg (fun h:E→L[ℝ]E=>h v) s)
  exact ⟨l,r,l.injective,r.surjective⟩

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.actual_marked_open_chartDiffeo_both_same_derivative_inverses
