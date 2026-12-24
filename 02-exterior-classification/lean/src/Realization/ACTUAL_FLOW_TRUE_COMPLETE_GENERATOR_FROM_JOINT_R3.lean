import TOD2_REALIZATION_ACTUAL_FLOW_NATIVE_INTERTWINING_FIELDS_AND_GENERATOR_R2

/-! Time-zero differentiation of one actual jointly smooth action
is its genuine complete generator at every time. -/
namespace EMClassification.ConverseGlue
open Set Function Filter Topology
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1080000
local notation "E" => SpaceTimeModel
variable {M:Type*} [TopologicalSpace M] [ChartedSpace E M]

theorem actual_original_joint_smooth_flow_generates_its_same_initial_velocity
    (φ:StationaryFlow M)
    (F:ContMDiff (RModel.prod STModel) STModel ∞ (fun z:ℝ×M=>φ.eval z.1 z.2)) :
    Generates φ (fun x=>velocity (fun t:ℝ=>φ.eval t x) 0) := by
  intro x
  have S (x:M) : ContMDiff RModel STModel ∞ (fun t:ℝ=>φ.eval t x) :=
    F.comp (contMDiff_id.prodMk contMDiff_const)
  refine ⟨S x,fun t=>?_⟩
  let c:=fun s:ℝ=>φ.eval s x
  let l:=fun s:ℝ=>s+t
  have H : (fun s:ℝ=>φ.eval s (φ.eval t x))=c∘l := funext (fun s=>(φ.add s t x).symm)
  have d : MDifferentiableAt RModel STModel c t:=(S x).contMDiffAt.mdifferentiableAt (by simp)
  have d' : HasDerivAt l 1 (0:ℝ):=(hasDerivAt_id 0).add_const t
  have l0:l 0=t:=zero_add t
  have Eq : (show ℝ from mfderiv RModel RModel l (0:ℝ) (show TangentSpace RModel (0:ℝ) from (1:ℝ)))=1 := by
    rw [mfderiv_eq_fderiv,d'.hasFDerivAt.fderiv]
    exact ContinuousLinearMap.toSpanSingleton_apply_one ℝ (1:ℝ)
  have A:=mfderiv_comp_apply_of_eq 0 d d'.differentiableAt.mdifferentiableAt l0 (show TangentSpace RModel (0:ℝ) from (1:ℝ))
  change (show E from velocity c t) = (show E from velocity (fun s:ℝ=>φ.eval s (φ.eval t x)) 0)
  rw [H]
  change (show E from mfderiv RModel STModel c t (show TangentSpace RModel t from (1:ℝ)))=
    (show E from mfderiv RModel STModel (c∘l) (0:ℝ) (show TangentSpace RModel (0:ℝ) from (1:ℝ)))
  exact ((congrArg (fun v:ℝ=>(show E from mfderiv RModel STModel c t v)) Eq).symm).trans A.symm

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.actual_original_joint_smooth_flow_generates_its_same_initial_velocity
