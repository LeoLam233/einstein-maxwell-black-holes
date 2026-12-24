import TOD6_HORIZON_LIGHT_SCREEN_FROM_WRITTEN_LORENTZ_R3

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section

theorem horizon_lightScreen_normalized_covector_initial_frame
    (B : ChartBilinear) (k X Y : SpaceTimeModel) (h : LightScreen B k X Y)
    (hs : ∀ u v, B u v = B v u) (hk : B k k = 0)
    (lam : SpaceTimeModel →L[ℝ] ℝ) (hLam : lam k = 1) :
    ∃ e : Fin 2 → SpaceTimeModel, (∀ i, lam (e i) = 0 ∧ B k (e i) = 0) ∧
      ∀ i j, B (e i) (e j) = if i=j then 1 else 0 := by
  let U := X + (-lam X) • k
  let V := Y + (-lam Y) • k
  let e : Fin 2 → SpaceTimeModel := ![U,V]
  have hUV : LightScreen B k U V := h.adjust hs hk _ _
  refine ⟨e,?_,?_⟩
  · intro i
    fin_cases i
    · change lam U = 0 ∧ B k U = 0
      exact ⟨by simp only [U,map_add,map_smul,smul_eq_mul,hLam,mul_one,add_neg_cancel],hUV.kX⟩
    · change lam V = 0 ∧ B k V = 0
      exact ⟨by simp only [V,map_add,map_smul,smul_eq_mul,hLam,mul_one,add_neg_cancel],hUV.kY⟩
  · intro i j
    fin_cases i <;> fin_cases j
    · change B U U = if (0:Fin 2)=0 then 1 else 0
      simpa using hUV.XX
    · change B U V = if (0:Fin 2)=1 then 1 else 0
      simpa only [ite_eq_right (by decide : (0:Fin 2) ≠ 1)] using hUV.XY
    · change B V U = if (1:Fin 2)=0 then 1 else 0
      simpa only [ite_eq_right (by decide : (1:Fin 2) ≠ 0)] using (hs V U).trans hUV.XY
    · change B V V = if (1:Fin 2)=1 then 1 else 0
      simpa using hUV.YY

end
end EMClassification
#print axioms EMClassification.horizon_lightScreen_normalized_covector_initial_frame