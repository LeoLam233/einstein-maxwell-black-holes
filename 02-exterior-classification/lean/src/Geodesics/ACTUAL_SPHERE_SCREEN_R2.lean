import GEODESIC_ACTUAL_AF_NULL_NORMAL_FRAME_R2

open Function
namespace EMClassification
noncomputable section

/-- Two spacelike orthonormal vectors perpendicular to k. -/
structure LightScreen (B : ChartBilinear) (k X Y : SpaceTimeModel) : Prop where
  kX : B k X = 0
  kY : B k Y = 0
  XX : B X X = 1
  YY : B Y Y = 1
  XY : B X Y = 0

theorem LightScreen.adjust {B : ChartBilinear} {k X Y : SpaceTimeModel}
    (h : LightScreen B k X Y) (hs : ∀ v w, B v w = B w v) (hk : B k k = 0) (r s : ℝ) :
    LightScreen B k (X + r • k) (Y + s • k) := by
  have hX := (hs X k).trans h.kX
  have hY := (hs Y k).trans h.kY
  constructor <;> simp only [map_add,add_apply,map_smul,smul_apply,hk,h.kX,h.kY,hX,hY,
    h.XX,h.YY,h.XY,smul_zero,add_zero]

theorem LightScreen.rescale {B : ChartBilinear} {k X Y : SpaceTimeModel}
    (h : LightScreen B k X Y) (r : ℝ) : LightScreen B (r • k) X Y := by
  refine ⟨?_,?_,h.XX,h.YY,h.XY⟩ <;> simp only [map_smul,smul_apply,h.kX,h.kY,smul_zero]

theorem actual_sphere_common_kernel (a : ActualEndUnitSphere) (f : SpaceModel →L[ℝ] ℝ) :
    ∃ u : SpaceModel, u ≠ 0 ∧ inner ℝ a.val u = 0 ∧ f u = 0 := by
  let A : SpaceModel →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun v => (inner ℝ a.val v, f v)
      map_add' := by intro u v; exact Prod.ext (inner_add_right _ _ _) (map_add _ _ _)
      map_smul' := by intro s u; exact Prod.ext (real_inner_smul_right _ _ _) (map_smul _ _ _) }
  by_contra! he
  have hi : Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    intro u hu
    by_contra hn
    exact he u hn (congrArg Prod.fst hu) (congrArg Prod.snd hu)
  have hd := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_prod,Module.finrank_self,finrank_euclideanSpace_fin] at hd
  exact (by decide : ¬ (3:ℕ) ≤ 1+1) hd

namespace ActualSpacelikeFrame
variable {B : ChartBilinear} {J : EndDerivative} {n : SpaceTimeModel}
    (F : ActualSpacelikeFrame B J n)
include F

theorem unit_tangent (a : ActualEndUnitSphere) (f : SpaceModel →L[ℝ] ℝ) :
    ∃ u : SpaceModel, u ≠ 0 ∧ inner ℝ a.val u = 0 ∧ f u = 0 ∧ B (J u) (J u) = 1 := by
  obtain ⟨w,hw,ha,hf⟩ := actual_sphere_common_kernel a f
  have hp : 0 < B (J w) (J w) :=
    lt_of_lt_of_le (by have := norm_pos_iff.mpr hw;positivity) (F.lower w)
  let r := Real.sqrt (B (J w) (J w))
  have hr : 0 < r := Real.sqrt_pos.mpr hp
  refine ⟨r⁻¹ • w,smul_ne_zero (inv_ne_zero hr.ne') hw,?_,?_,?_⟩
  · rw [real_inner_smul_right,ha,mul_zero]
  · rw [map_smul,hf,smul_zero]
  · simp only [map_smul,smul_apply,smul_eq_mul]
    rw [← show r^2 = B (J w) (J w) from Real.sq_sqrt hp.le]
    field_simp

theorem screen (a : ActualEndUnitSphere) (k : SpaceTimeModel)
    (hn : ∀ u, inner ℝ a.val u = 0 → B k (J u) = 0) :
    ∃ u v : SpaceModel, u ≠ 0 ∧ v ≠ 0 ∧ inner ℝ a.val u = 0 ∧ inner ℝ a.val v = 0 ∧
      LightScreen B k (J u) (J v) := by
  obtain ⟨u,hu,ha,_,hX⟩ := F.unit_tangent a 0
  obtain ⟨v,hv,hb,hXY,hY⟩ := F.unit_tangent a ((B (J u)).comp J)
  exact ⟨u,v,hu,hv,ha,hb,hn _ ha,hn _ hb,hX,hY,hXY⟩

/-- Every unit screen vector meets the sphere tangent plane in a unique
representative modulo k. Here we construct that representative. -/
theorem meet (a : ActualEndUnitSphere) (k X : SpaceTimeModel)
    (hk : B k k = 0) (hn : ∀ u, inner ℝ a.val u = 0 → B k (J u) = 0)
    (hβ : B k (J a.val) ≠ 0) (hp : B k X = 0) (hx : B X X = 1) :
    ∃ (r : ℝ) (v : SpaceModel), v ≠ 0 ∧ inner ℝ a.val v = 0 ∧ X + r • k = J v := by
  obtain ⟨t,u,hu⟩ := F.split k
  obtain ⟨s,w,hw⟩ := F.split X
  have ht : t ≠ 0 := by
    intro h0
    rw [h0,zero_smul,zero_add] at hu
    have hz : B (J u) (J u) = 0 := by rw [← hu,hk]
    have h : u = 0 := norm_eq_zero.mp (by nlinarith [F.lower u,norm_nonneg u])
    exact hβ (by rw [hu,h,map_zero,map_zero,zero_apply])
  let r := -s/t
  let v := w + r • u
  have he : X + r • k = J v := by
    have hh : s + r*t = 0 := by unfold r;field_simp;ring
    rw [hw,hu,smul_add,smul_smul,add_add_add_comm,← add_smul,hh,zero_smul,zero_add]
    exact (show J v = _ by unfold v;rw [map_add,map_smul]).symm
  have hp' : B k (J v) = 0 := by rw [← he,map_add,map_smul,hp,hk,smul_zero,zero_add]
  have hi : inner ℝ a.val v = 0 := by
    have h : B k (J v) = inner ℝ a.val v * B k (J a.val) :=
      actual_sphere_covector a ((B k).comp J) hn v
    exact (mul_eq_zero.mp (h.symm.trans hp')).resolve_right hβ
  refine ⟨r,v,?_,hi,he⟩
  intro h0
  have h := congrArg (B X) he
  rw [map_add,map_smul,hx,F.symm X k,hp,smul_zero,add_zero,h0,map_zero,map_zero] at h
  exact one_ne_zero h
end ActualSpacelikeFrame
end
end EMClassification
#print axioms EMClassification.LightScreen.adjust
#print axioms EMClassification.LightScreen.rescale
#print axioms EMClassification.actual_sphere_common_kernel
#print axioms EMClassification.ActualSpacelikeFrame.unit_tangent
#print axioms EMClassification.ActualSpacelikeFrame.screen
#print axioms EMClassification.ActualSpacelikeFrame.meet
