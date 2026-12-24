import integration_tod3.RecoveryActualFlatTransitionOriginalEuclideanMotion
import integration_tod3.RecoveryActualFlatDevelopmentNonabelianGerms
import Mathlib.GroupTheory.Perm.Basic

/-! The structure group in the actual developing cover is the full
Euclidean group, not merely additive constants. Equality in an
original open chart on a germ determines the whole rigid motion. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function SpinClifford
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

def actualRecoveryEuclideanMotionGroup : Subgroup (Equiv.Perm SpaceModel) where
  carrier := {f | ∃ U : SpaceModel≃ₗᵢ[ℝ]SpaceModel,∃ b : SpaceModel,∀ x,f x=U x+b}
  one_mem' := ⟨LinearIsometryEquiv.refl ℝ SpaceModel,0,fun x=>by simp⟩
  mul_mem' := by
    rintro f g ⟨U,b,hf⟩ ⟨V,c,hg⟩
    refine ⟨V.trans U,U c+b,fun x=>?_⟩
    change f (g x)=U (V x)+(U c+b)
    rw [hf,hg,map_add,add_assoc]
  inv_mem' := by
    rintro f ⟨U,b,hf⟩
    refine ⟨U.symm,-(U.symm b),fun x=>?_⟩
    have H := congrArg U.symm (hf (f.symm x))
    rw [f.apply_symm_apply,map_add,U.symm_apply_apply] at H
    change f.symm x=U.symm x+ -(U.symm b)
    rw [H]
    abel

abbrev ActualRecoveryEuclideanMotion := actualRecoveryEuclideanMotionGroup

def actualRecoveryMakeEuclideanMotion (U : SpaceModel≃ₗᵢ[ℝ]SpaceModel) (b : SpaceModel) :
    ActualRecoveryEuclideanMotion :=
  ⟨{ toFun := fun x=>U x+b
     invFun := fun x=>U.symm (x-b)
     left_inv := fun x=>by simp
     right_inv := fun x=>by simp },U,b,fun _=>rfl⟩

theorem actual_recovery_euclidean_motion_realization (g : ActualRecoveryEuclideanMotion) :
    ∃ U : SpaceModel≃ₗᵢ[ℝ]SpaceModel,∃ b : SpaceModel,∀ x,g • x=U x+b := g.property

theorem actual_recovery_euclidean_motion_germ_faithful (g h : ActualRecoveryEuclideanMotion)
    (z : SpaceModel) (agree : (fun y : SpaceModel=>g • y)=ᶠ[𝓝 z](fun y=>h • y)) : g=h := by
  obtain ⟨U,b,hU⟩ := actual_recovery_euclidean_motion_realization g
  obtain ⟨V,c,hV⟩ := actual_recovery_euclidean_motion_realization h
  have E : (fun y=>U y+b)=ᶠ[𝓝 z](fun y=>V y+c) := by
    filter_upwards [agree] with y hy
    exact (hU y).symm.trans (hy.trans (hV y))
  let L (A : SpaceModel≃ₗᵢ[ℝ]SpaceModel) := A.toContinuousLinearEquiv.toContinuousLinearMap
  have D (A : SpaceModel≃ₗᵢ[ℝ]SpaceModel) (d : SpaceModel) :
      HasFDerivAt (fun y=>A y+d) (L A) z := (L A).hasFDerivAt.add_const d
  have H := E.fderiv_eq (𝕜:=ℝ)
  rw [(D U b).fderiv,(D V c).fderiv] at H
  have lin (v : SpaceModel) : U v=V v := congrArg (fun T : SpaceModel→L[ℝ]SpaceModel=>T v) H
  have ev : U z+b=V z+c := E.self_of_nhds
  rw [lin] at ev
  have bc := add_left_cancel ev
  apply Subtype.ext
  apply Equiv.ext
  intro v
  change g • v=h • v
  rw [hU,hV,lin,bc]

theorem actual_recovery_euclidean_motion_faithful_in_original_open_chart
    {B : Type*} [TopologicalSpace B] (e : OpenPartialHomeomorph B SpaceModel)
    (x : B) (hx : x∈e.source) (g h : ActualRecoveryEuclideanMotion)
    (agree : (fun y : B=>g • e y)=ᶠ[𝓝 x](fun y=>h • e y)) : g=h := by
  apply actual_recovery_euclidean_motion_germ_faithful g h (e x)
  have hy := e.map_source hx
  have T := e.symm.continuousOn.continuousAt (e.open_target.mem_nhds hy)
  change Tendsto e.symm (𝓝 (e x)) (𝓝 (e.symm (e x))) at T
  rw [e.left_inv hx] at T
  have H := agree.comp_tendsto T
  filter_upwards [H,e.open_target.eventually_mem hy] with y eq q
  change g • e (e.symm y)=h • e (e.symm y) at eq
  rwa [e.right_inv q] at eq

#print axioms actual_recovery_euclidean_motion_realization
#print axioms actual_recovery_euclidean_motion_germ_faithful
#print axioms actual_recovery_euclidean_motion_faithful_in_original_open_chart
end
end EMClassification.Tod3.Recovery
