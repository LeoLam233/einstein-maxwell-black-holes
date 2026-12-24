import GEODESIC_ACTUAL_SPHERE_RADIAL_SIDE
import GEODESIC_ACTUAL_NORMAL_ENERGY
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open Function
namespace EMClassification
noncomputable section

abbrev EndDerivative := SpaceModel →L[ℝ] SpaceTimeModel

/-- Pointwise cut geometry. The energy lower bound is a consequence
of the original end falloff; it is only used far out on the end. -/
structure ActualSpacelikeFrame (B : ChartBilinear) (J : EndDerivative)
    (n : SpaceTimeModel) : Prop where
  symm : ∀ x y, B x y = B y x
  unit : B n n = -1
  normal : ∀ v, B n (J v) = 0
  lower : ∀ v, (1/2:ℝ) * ‖v‖^2 ≤ B (J v) (J v)

namespace ActualSpacelikeFrame

variable {B : ChartBilinear} {J : EndDerivative} {n : SpaceTimeModel}
    (F : ActualSpacelikeFrame B J n)

include F

theorem split (k : SpaceTimeModel) : ∃ (t : ℝ) (v : SpaceModel), k = t • n + J v := by
  let A : (ℝ × SpaceModel) →ₗ[ℝ] SpaceTimeModel :=
    { toFun := fun w => w.1 • n + J w.2
      map_add' := by intro x y; simp only [Prod.fst_add,Prod.snd_add,add_smul,map_add];abel
      map_smul' := by intro a x; simp only [Prod.smul_fst,Prod.smul_snd,map_smul,
        smul_add,smul_smul,smul_eq_mul,RingHom.id_apply] }
  have hin : Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    rintro ⟨t,v⟩ he
    change t • n + J v = 0 at he
    have ht := congrArg (B n) he
    rw [map_add,map_smul,F.unit,F.normal,map_zero,smul_eq_mul] at ht
    have ht0 : t = 0 := by linarith
    rw [ht0,zero_smul,zero_add] at he
    have hv := F.lower v
    rw [he,map_zero] at hv
    exact Prod.ext ht0 (norm_eq_zero.mp (by nlinarith [norm_nonneg v]))
  have he : Module.finrank ℝ (ℝ × SpaceModel) = Module.finrank ℝ SpaceTimeModel := by
    rw [Module.finrank_prod,Module.finrank_self,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin]
  obtain ⟨⟨t,v⟩,h⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=A) he).mp hin k
  exact ⟨t,v,h.symm⟩

theorem null_unit_split (a : ActualEndUnitSphere) (k : SpaceTimeModel)
    (hk : B k k = 0) (ha : ∀ u, B k (J u) = inner ℝ a.val u) :
    ∃ (t : ℝ) (v : SpaceModel), k = t • n + J v ∧ |t| ≤ 2 ∧ ‖v‖ ≤ 2 := by
  obtain ⟨t,v,h⟩ := F.split k
  have hp : B (J v) (J v) = inner ℝ a.val v := by
    have e := ha v
    rw [h,map_add,add_apply,map_smul,smul_apply,F.normal,smul_zero,zero_add] at e
    exact e
  have hnv : B (J v) n = 0 := (F.symm _ _).trans (F.normal _)
  have htn : B k n = -t := by
    rw [h,map_add,add_apply,map_smul,smul_apply,hnv,add_zero,F.unit,smul_eq_mul,mul_neg_one]
  have ht : t^2 = inner ℝ a.val v := by
    have e : B k (t • n + J v) = 0 := by rw [← h]; exact hk
    rw [map_add,map_smul,htn,ha v,smul_eq_mul] at e
    nlinarith only [e]
  have hm := (le_abs_self _).trans (abs_real_inner_le_norm a.val v)
  rw [norm_eq_of_mem_sphere a,one_mul] at hm
  have hv : ‖v‖ ≤ 2 := by nlinarith [F.lower v]
  exact ⟨t,v,h,by nlinarith [sq_abs t],hv⟩

theorem null_radial_split (a : ActualEndUnitSphere) (k : SpaceTimeModel)
    (hk : B k k = 0) (hn : ∀ w, inner ℝ a.val w = 0 → B k (J w) = 0)
    (hβ : B k (J a.val) ≠ 0) :
    ∃ (t : ℝ) (v : SpaceModel), (B k (J a.val))⁻¹ • k = t • n + J v ∧ |t| ≤ 2 ∧ ‖v‖ ≤ 2 := by
  apply F.null_unit_split a
  · simp only [map_smul,smul_apply,hk,smul_zero]
  intro u
  have e : B k (J u) = inner ℝ a.val u * B k (J a.val) :=
    actual_sphere_covector a ((B k).comp J) hn u
  rw [map_smul,smul_apply,smul_eq_mul,e,mul_comm (inner ℝ a.val u),inv_mul_cancel_left₀ hβ]

end ActualSpacelikeFrame
end
end EMClassification
#print axioms EMClassification.ActualSpacelikeFrame.split
#print axioms EMClassification.ActualSpacelikeFrame.null_unit_split
#print axioms EMClassification.ActualSpacelikeFrame.null_radial_split
