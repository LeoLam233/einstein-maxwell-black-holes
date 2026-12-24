import TOD6_HORIZON_ACTUAL_CORNER_ACTUAL_TRANSVERSE_AXIS_SPLIT
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

open Set Filter Function Metric
open scoped RealInnerProductSpace
namespace EMClassification
noncomputable section

/-- The genuine codimension-one transverse plane of the same
nonzero original spatial axis. -/
def OriginalCornerTransversePlane (e : SpaceModel) : Submodule ℝ SpaceModel :=
  LinearMap.ker ((innerSL ℝ e).toLinearMap)

def originalCornerTransversePlusAxis (e : SpaceModel) :
    (OriginalCornerTransversePlane e × ℝ) →ₗ[ℝ] SpaceModel where
  toFun p := (p.1:SpaceModel)+p.2 • e
  map_add' p q := by
    change (p.1:SpaceModel)+(q.1:SpaceModel)+(p.2+q.2) • e =
      ((p.1:SpaceModel)+p.2 • e)+((q.1:SpaceModel)+q.2 • e)
    rw [add_smul]
    abel
  map_smul' r p := by
    change r • (p.1:SpaceModel)+(r*p.2) • e = r • ((p.1:SpaceModel)+p.2 • e)
    rw [smul_add,smul_smul]

theorem original_corner_transverse_plus_axis_bijective
    (e : SpaceModel) (he : ‖e‖ = 1) : Bijective (originalCornerTransversePlusAxis e) := by
  constructor
  · intro p q h
    let x := originalCornerTransversePlusAxis e p
    obtain ⟨_,_,hUnique⟩ := horizon_corner_actual_transverse_axis_split e x he
    have hp : p.2 • e+(p.1:SpaceModel) = x := by
      change p.2 • e+(p.1:SpaceModel) = (p.1:SpaceModel)+p.2 • e
      exact add_comm _ _
    have hq : q.2 • e+(q.1:SpaceModel) = x := by
      change q.2 • e+(q.1:SpaceModel) = originalCornerTransversePlusAxis e p
      rw [h]
      exact add_comm _ _
    have hnP : inner ℝ e (p.1:SpaceModel) = 0 := p.1.property
    have hnQ : inner ℝ e (q.1:SpaceModel) = 0 := q.1.property
    obtain ⟨hp₀,hp₁⟩ := hUnique p.2 (p.1:SpaceModel) hp hnP
    obtain ⟨hq₀,hq₁⟩ := hUnique q.2 (q.1:SpaceModel) hq hnQ
    exact Prod.ext (Subtype.ext (hp₁.trans hq₁.symm)) (hp₀.trans hq₀.symm)
  · intro x
    let t := inner ℝ e x
    let y := x-t • e
    obtain ⟨h,hO,_⟩ := horizon_corner_actual_transverse_axis_split e x he
    let z : OriginalCornerTransversePlane e := ⟨y,hO⟩
    refine ⟨(z,t),?_⟩
    change y+t • e = x
    rw [add_comm]
    exact h.symm

def originalCornerTransverseFrame (e : SpaceModel) (he : ‖e‖ = 1) :
    (OriginalCornerTransversePlane e × ℝ) ≃ₗ[ℝ] SpaceModel :=
  LinearEquiv.ofBijective (originalCornerTransversePlusAxis e) (original_corner_transverse_plus_axis_bijective e he)

end
end EMClassification
#print axioms EMClassification.original_corner_transverse_plus_axis_bijective
