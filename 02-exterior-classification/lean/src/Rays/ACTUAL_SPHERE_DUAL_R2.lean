import GEODESIC_ACTUAL_AF_NULL_NORMAL_FRAME_R2
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.ContDiff.Operations

open Function
open scoped ContDiff
namespace EMClassification
noncomputable section

def cutPull (B : ChartBilinear) (J : EndDerivative) :
    SpaceTimeModel →L[ℝ] (SpaceModel →L[ℝ] ℝ) :=
  ((ContinuousLinearMap.compL ℝ SpaceModel SpaceTimeModel ℝ).flip J).comp B

def cutGram (B : ChartBilinear) (J : EndDerivative) := (cutPull B J).comp J

def sphereDual (B : ChartBilinear) (J : EndDerivative) (a : SpaceModel) :=
  (cutGram B J).inverse (innerSL ℝ a)

def sphereNorm (B : ChartBilinear) (J : EndDerivative) (a : SpaceModel) :=
  Real.sqrt (B (J (sphereDual B J a)) (J (sphereDual B J a)))

def sphereNu (B : ChartBilinear) (J : EndDerivative) (a : SpaceModel) :=
  (sphereNorm B J a)⁻¹ • J (sphereDual B J a)

def cutPlane (B : ChartBilinear) (J : EndDerivative) (T : SpaceTimeModel) :=
  T - J ((cutGram B J).inverse (cutPull B J T))

namespace ActualSpacelikeFrame
variable {B : ChartBilinear} {J : EndDerivative} {n : SpaceTimeModel}
    (F : ActualSpacelikeFrame B J n)
include F

theorem induced_pos {v : SpaceModel} (hv : v ≠ 0) : 0 < B (J v) (J v) :=
  lt_of_lt_of_le (by have h := norm_pos_iff.mpr hv; positivity) (F.lower v)

theorem gram_inv : (cutGram B J).IsInvertible := by
  let A := (cutGram B J).toLinearMap
  have hin : Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    intro v he
    have hv : B (J v) (J v) = 0 := congrArg (fun f : SpaceModel →L[ℝ] ℝ => f v) he
    by_contra hn
    exact (F.induced_pos hn).ne' hv
  have hd : Module.finrank ℝ SpaceModel = Module.finrank ℝ (SpaceModel →L[ℝ] ℝ) :=
    (InnerProductSpace.toDual ℝ SpaceModel).toLinearEquiv.finrank_eq
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=A) hd).mp hin
  exact ⟨(LinearEquiv.ofBijective A ⟨hin,hs⟩).toContinuousLinearEquiv,rfl⟩

theorem dual_eq (a v : SpaceModel) : B (J (sphereDual B J a)) (J v) = inner ℝ a v :=
  congrArg (fun f : SpaceModel →L[ℝ] ℝ => f v) (F.gram_inv.self_apply_inverse (innerSL ℝ a))

theorem dual_pos (a : ActualEndUnitSphere) : 0 < B (J (sphereDual B J a)) (J (sphereDual B J a)) := by
  apply F.induced_pos
  intro he
  have ha := F.dual_eq a a
  rw [he,map_zero,map_zero,zero_apply,real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere a] at ha
  norm_num at ha

theorem sphere_norm_pos (a : ActualEndUnitSphere) : 0 < sphereNorm B J a :=
  Real.sqrt_pos.mpr (F.dual_pos a)

theorem cutPlane_normal (T : SpaceTimeModel) (v : SpaceModel) : B (cutPlane B J T) (J v) = 0 := by
  unfold cutPlane
  rw [map_sub,sub_apply,sub_eq_zero]
  exact (congrArg (fun f : SpaceModel →L[ℝ] ℝ => f v)
    (F.gram_inv.self_apply_inverse (cutPull B J T))).symm

theorem cutPlane_eq (T : SpaceTimeModel) : cutPlane B J T = -(B T n) • n := by
  obtain ⟨t,v,h⟩ := F.split (cutPlane B J T)
  have he := F.cutPlane_normal T v
  rw [h,map_add,add_apply,map_smul,smul_apply,F.normal,smul_zero,zero_add] at he
  have hv : v = 0 := by by_contra hn; exact (F.induced_pos hn).ne' he
  rw [hv,map_zero,add_zero] at h
  have ht := congrArg (B n) h
  unfold cutPlane at ht
  rw [map_sub,F.normal,sub_zero,map_smul,F.unit,smul_eq_mul,F.symm n T] at ht
  rw [h,show -(B T n) = t by linarith]

end ActualSpacelikeFrame
end
end EMClassification
#print axioms EMClassification.ActualSpacelikeFrame.induced_pos
#print axioms EMClassification.ActualSpacelikeFrame.gram_inv
#print axioms EMClassification.ActualSpacelikeFrame.dual_eq
#print axioms EMClassification.ActualSpacelikeFrame.dual_pos
#print axioms EMClassification.ActualSpacelikeFrame.sphere_norm_pos
#print axioms EMClassification.ActualSpacelikeFrame.cutPlane_normal
#print axioms EMClassification.ActualSpacelikeFrame.cutPlane_eq
