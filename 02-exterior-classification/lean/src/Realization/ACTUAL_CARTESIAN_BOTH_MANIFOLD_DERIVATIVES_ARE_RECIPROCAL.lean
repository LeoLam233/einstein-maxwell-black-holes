
import TOD2_REALIZATION_ACTUAL_CARTESIAN_SMOOTH_INVERSE_CHART_FROM_SUBTYPE_R2

/-! Both differentials of a true open chart and its exact inverse
are the same actual reciprocal maps on the original domains. -/
namespace EMClassification.ConverseGlue
open Set Function Filter Topology TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
local notation "E" => SpaceTimeModel
variable {M:Type*} [TopologicalSpace M] [ChartedSpace E M]

set_option backward.isDefEq.respectTransparency false in
theorem original_actual_native_chart_reciprocal_derivative_from_same_inverse
    (U:Opens E) (f:U→M) (I:IsOpenEmbedding f)
    (C:ChartDiffeo (range f) (U:Set E))
    (V:∀x:U,C.toFun (f x)=x.val∧C.invFun x.val=f x)
    (J:U→E≃L[ℝ]E)
    (D:∀x:U,∀u:E,(mfderiv STModel STModel C.invFun x.val u:E)=J x u)
    (x:U) (u:E) :
    (mfderiv STModel STModel C.toFun (f x) (J x u):E)=u := by
  have A:MDifferentiableAt STModel STModel C.toFun (f x):=
    (C.smooth.contMDiffAt (I.isOpen_range.mem_nhds (mem_range_self x))).mdifferentiableAt (by simp)
  have B:MDifferentiableAt STModel STModel C.invFun x.val:=
    (C.inv_smooth.contMDiffAt (U.isOpen.mem_nhds x.property)).mdifferentiableAt (by simp)
  have H : C.toFun∘C.invFun=ᶠ[𝓝 x.val](id:E→E):=
    (U.isOpen.eventually_mem x.property).mono (fun w W=>C.right_inv W)
  have P := mfderiv_comp_apply_of_eq x.val A B (V x).2 u
  have L: (mfderiv STModel STModel (C.toFun∘C.invFun) x.val u:E)=u:=by
    have K:=H.mfderiv_eq (I:=STModel) (I':=STModel)
    exact congrArg (fun A:E→L[ℝ]E=>A u) (K.trans (mfderiv_id (I:=STModel) (x:=x.val)))
  have Q : (mfderiv STModel STModel C.toFun (f x) (mfderiv STModel STModel C.invFun x.val u):E)=
      mfderiv STModel STModel C.toFun (f x) (J x u):=
    congrArg (fun w:E=>(mfderiv STModel STModel C.toFun (f x) w:E)) (D x u)
  exact Q.symm.trans (P.symm.trans L)

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_actual_native_chart_reciprocal_derivative_from_same_inverse
