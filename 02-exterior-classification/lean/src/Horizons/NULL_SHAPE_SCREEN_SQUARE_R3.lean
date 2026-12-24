import GEODESIC_ACTUAL_RICCI_SCREEN_R2
import TOD6_HORIZON_ZERO_RICCATI_TRACE_R4

open Set Filter Function
open scoped Topology BigOperators Matrix
namespace EMClassification
noncomputable section

theorem horizon_null_shape_square_is_screen_matrix_square
    (B : ChartBilinear) (k X Y : SpaceTimeModel) (h : LightScreen B k X Y)
    (hs : ∀ u v, B u v = B v u) (hk : B k k = 0)
    {t : SpaceTimeModel} (ht : B k t ≠ 0)
    (A : SpaceTimeModel →ₗ[ℝ] SpaceTimeModel) (κ : ℝ)
    (hAk : A k = κ • k) (hSelf : ∀ v w, B (A v) w = B (A w) v) :
    let e := ![X,Y]
    let S : Matrix (Fin 2) (Fin 2) ℝ := fun i j => B (e i) (A (e j))
    (∀ i j, S i j = S j i) ∧
    B X (A (A X)) + B Y (A (A Y)) = Matrix.trace (S*S) := by
  dsimp only
  let e := ![X,Y]
  let S : Matrix (Fin 2) (Fin 2) ℝ := fun i j => B (e i) (A (e j))
  have hPerpX : B k (A X) = 0 := by
    rw [hs k (A X),hSelf X k,hAk,map_smul,smul_apply,h.kX,smul_zero]
  have hPerpY : B k (A Y) = 0 := by
    rw [hs k (A Y),hSelf Y k,hAk,map_smul,smul_apply,h.kY,smul_zero]
  obtain ⟨n,hkn,hXn,hYn⟩ := h.transverse hs ht
  have hX := h.decompose hs hk hkn hXn hYn _ hPerpX
  have hY := h.decompose hs hk hkn hXn hYn _ hPerpY
  have hC : B X (A Y) = B Y (A X) := (hs _ _).trans ((hSelf _ _).trans (hs _ _))
  have hS (i j : Fin 2) : S i j = S j i := (hs _ _).trans ((hSelf _ _).trans (hs _ _))
  refine ⟨hS,?_⟩
  have hAX : B X (A (A X)) = (B X (A X))^2+(B Y (A X))*B X (A Y) := by
    have hAX' := congrArg A hX
    rw [hAX']
    simp only [map_add,map_smul,smul_eq_mul,hAk]
    rw [hs X k,h.kX]
    ring
  have hAY : B Y (A (A Y)) = (B Y (A Y))^2+(B X (A Y))*B Y (A X) := by
    have hAY' := congrArg A hY
    rw [hAY']
    simp only [map_add,map_smul,smul_eq_mul,hAk]
    rw [hs Y k,h.kY]
    ring
  change _ = Matrix.trace (S*S)
  rw [hAX,hAY]
  simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_two,Matrix.mul_apply]
  change _ = (B X (A X)*B X (A X)+B X (A Y)*B Y (A X))+
    (B Y (A X)*B X (A Y)+B Y (A Y)*B Y (A Y))
  ring

end
end EMClassification
#print axioms EMClassification.horizon_null_shape_square_is_screen_matrix_square
