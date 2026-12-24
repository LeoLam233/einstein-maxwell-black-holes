import GEODESIC_ACTUAL_RICCI_SCREEN_R2

open Set Filter Function
open scoped Topology BigOperators
namespace EMClassification
noncomputable section

/-- Derivatives of any orthonormal screen frame make cancelling
contributions to the derivative of the screen trace. Their radical
components are invisible to the same self-adjoint null shape. -/
theorem horizon_screen_frame_trace_derivative_cancels
    (B : ChartBilinear) (k X Y X' Y' : SpaceTimeModel)
    (h : LightScreen B k X Y) (hs : ∀ u v, B u v = B v u) (hk : B k k = 0)
    {t : SpaceTimeModel} (ht : B k t ≠ 0)
    (A : SpaceTimeModel →ₗ[ℝ] SpaceTimeModel) (κ : ℝ)
    (hAk : A k = κ • k) (hSelf : ∀ v w, B (A v) w = B (A w) v)
    (hXp : B k X' = 0) (hYp : B k Y' = 0)
    (hXX : B X X' = 0) (hYY : B Y Y' = 0)
    (hXY : B Y X' + B X Y' = 0) :
    B X (A X') + B X' (A X) + B Y (A Y') + B Y' (A Y) = 0 := by
  obtain ⟨n,hkn,hXn,hYn⟩ := h.transverse hs ht
  have hXrepr := h.decompose hs hk hkn hXn hYn X' hXp
  have hYrepr := h.decompose hs hk hkn hXn hYn Y' hYp
  have hXread : B X (A X') = (B Y X')*B X (A Y) := by
    conv_lhs => rw [hXrepr]
    simp only [map_add,map_smul,smul_eq_mul,hAk,hXX,zero_mul,add_zero]
    rw [hs X k,h.kX]
    ring
  have hYread : B Y (A Y') = (B X Y')*B Y (A X) := by
    conv_lhs => rw [hYrepr]
    simp only [map_add,map_smul,smul_eq_mul,hAk,hYY,zero_mul,add_zero]
    rw [hs Y k,h.kY]
    ring
  have hCross : B X (A Y) = B Y (A X) := (hs _ _).trans ((hSelf Y X).trans (hs _ _))
  have hAX : B X' (A X) = B X (A X') := (hs _ _).trans ((hSelf X X').trans (hs _ _))
  have hAY : B Y' (A Y) = B Y (A Y') := (hs _ _).trans ((hSelf Y Y').trans (hs _ _))
  rw [hAX,hAY,hXread,hYread,hCross]
  nlinarith only [mul_eq_zero_of_left hXY (B Y (A X))]

end
end EMClassification
#print axioms EMClassification.horizon_screen_frame_trace_derivative_cancels
