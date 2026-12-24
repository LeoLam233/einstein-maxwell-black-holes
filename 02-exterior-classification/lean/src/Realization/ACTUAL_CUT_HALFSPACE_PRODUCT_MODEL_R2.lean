import INPUT_FOUNDATION
import Mathlib.Geometry.Manifold.Instances.Real

/-! Exact chart models for an ordinary spatial three-plane and
a one-sided radial variable times a spatial two-plane. -/
namespace EMClassification.ConverseGlue
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

def actualThreeSpaceSplitCLE : (ℝ×(ℝ×ℝ))≃L[ℝ]SpaceModel :=
  (show (ℝ×(ℝ×ℝ))≃ₗ[ℝ]SpaceModel from {
    toFun:=fun x=>WithLp.toLp 2 ![x.1,x.2.1,x.2.2]
    invFun:=fun z=>(z 0,z 1,z 2)
    left_inv:=fun _=>rfl
    right_inv:=fun z=>by
      apply PiLp.ext
      intro i
      fin_cases i <;> rfl
    map_add':=fun x y=>by
      apply PiLp.ext
      intro i
      fin_cases i <;> rfl
    map_smul':=fun a x=>by
      apply PiLp.ext
      intro i
      fin_cases i <;> rfl }).toContinuousLinearEquiv

def actualCutHalfspaceProductHomeomorph :
    (Ici (0:ℝ)×(ℝ×ℝ))≃ₜEuclideanHalfSpace 3 := by
  let L:=actualThreeSpaceSplitCLE
  let f:=fun x:Ici (0:ℝ)×(ℝ×ℝ)=>
    (⟨L (x.1.val,x.2),show 0≤x.1.val from x.1.property⟩:EuclideanHalfSpace 3)
  let g:=fun z:EuclideanHalfSpace 3=>((⟨(L.symm z.val).1,z.property⟩:Ici (0:ℝ)),(L.symm z.val).2)
  refine ⟨⟨f,g,?_,?_⟩,?_,?_⟩
  · intro x
    change ((⟨(L.symm (L (x.1.val,x.2))).1,_⟩:Ici (0:ℝ)),(L.symm (L (x.1.val,x.2))).2)=x
    have E:=L.symm_apply_apply (x.1.val,x.2)
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg (fun z:ℝ×(ℝ×ℝ)=>z.1) E
    · exact congrArg (fun z:ℝ×(ℝ×ℝ)=>z.2) E
  · intro z
    apply Subtype.ext
    exact L.apply_symm_apply z.val
  · apply Continuous.subtype_mk
    exact L.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  · have C:=L.symm.continuous.comp (continuous_subtype_val : Continuous (Subtype.val:EuclideanHalfSpace 3→SpaceModel))
    exact ((continuous_fst.comp C).subtype_mk _).prodMk (continuous_snd.comp C)

theorem actualCut_positiveRadialProduct_is_open_in_halfspace :
    IsOpen {x:EuclideanHalfSpace 3|0<x.val 0} := by
  exact isOpen_lt continuous_const ((continuous_fst.comp actualThreeSpaceSplitCLE.symm.continuous).comp
    continuous_subtype_val)

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.actualThreeSpaceSplitCLE
#print axioms EMClassification.ConverseGlue.actualCutHalfspaceProductHomeomorph
#print axioms EMClassification.ConverseGlue.actualCut_positiveRadialProduct_is_open_in_halfspace
