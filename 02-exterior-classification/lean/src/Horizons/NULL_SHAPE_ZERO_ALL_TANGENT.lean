import GEODESIC_ACTUAL_RICCI_SCREEN_R2

open Set Function
open scoped Topology
namespace EMClassification
noncomputable section

theorem horizon_null_shape_zero_on_entire_tangent
    (B : ChartBilinear) (k X Y : SpaceTimeModel) (h : LightScreen B k X Y)
    (hs : ∀ u v, B u v = B v u) (hk : B k k = 0)
    {t : SpaceTimeModel} (ht : B k t ≠ 0)
    (A : SpaceTimeModel →ₗ[ℝ] SpaceTimeModel) (κ : ℝ) (hAk : A k = κ • k)
    (hSelf : ∀ v w, B (A v) w = B (A w) v)
    (hZero : ∀ a ∈ ({X,Y} : Set SpaceTimeModel), ∀ b ∈ ({X,Y} : Set SpaceTimeModel),
      B a (A b) = 0) :
    ∀ a b, B k a = 0 → B k b = 0 → B (A a) b = 0 := by
  obtain ⟨n,hkn,hXn,hYn⟩ := h.transverse hs ht
  have hX : X ∈ ({X,Y} : Set SpaceTimeModel) := by simp
  have hY : Y ∈ ({X,Y} : Set SpaceTimeModel) := by simp
  have hSk (v : SpaceTimeModel) (hv : B k v = 0) : B (A k) v = 0 := by
    rw [hAk,map_smul,smul_apply,hv,smul_zero]
  have hSX (v : SpaceTimeModel) (hv : B k v = 0) : B (A X) v = 0 := by
    rw [h.decompose hs hk hkn hXn hYn v hv]
    rw [map_add,map_add,map_smul,map_smul,map_smul,hSelf X k,hSk X h.kX]
    rw [hs (A X) X,hs (A X) Y,hZero X hX X hX,hZero Y hY X hX]
    simp
  have hSY (v : SpaceTimeModel) (hv : B k v = 0) : B (A Y) v = 0 := by
    rw [h.decompose hs hk hkn hXn hYn v hv]
    rw [map_add,map_add,map_smul,map_smul,map_smul,hSelf Y k,hSk Y h.kY]
    rw [hs (A Y) X,hs (A Y) Y,hZero X hX Y hY,hZero Y hY Y hY]
    simp
  intro a b ha hb
  rw [h.decompose hs hk hkn hXn hYn a ha]
  simp only [map_add,add_apply,map_smul,smul_apply,hSk b hb,hSX b hb,hSY b hb,smul_zero,add_zero]

end
end EMClassification
#print axioms EMClassification.horizon_null_shape_zero_on_entire_tangent
