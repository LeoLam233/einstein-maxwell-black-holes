import GEODESIC_ACTUAL_RICCI_SCREEN_R2

open Set Filter Function
open scoped Topology BigOperators
namespace EMClassification
noncomputable section

/-- Self-adjoint ∇k at a null pregeodesic has two transverse trace
contributions equal to its non-affinity κ; the remainder is exactly
the two-dimensional screen expansion. -/
theorem horizon_pregeodesic_trace_screen
    (B : ChartBilinear) (k X Y : SpaceTimeModel) (h : LightScreen B k X Y)
    (hs : ∀ u v, B u v = B v u) (hk : B k k = 0)
    {t : SpaceTimeModel} (ht : B k t ≠ 0)
    (A : SpaceTimeModel →ₗ[ℝ] SpaceTimeModel) (κ : ℝ)
    (hAk : A k = κ • k) (hSelf : ∀ v w, B (A v) w = B (A w) v) :
    axisTrace A = 2*κ + (B X (A X)+B Y (A Y)) := by
  obtain ⟨n,hkn,hXn,hYn⟩ := h.transverse hs ht
  let P := ((B n).toLinearMap.smulRight k) + ((B k).toLinearMap.smulRight n)
  let C := A - κ • P
  have hP (w : SpaceTimeModel) : P w = B n w • k+B k w • n := rfl
  have hPk : P k = k := by
    rw [hP,hs n k,hkn,hk,one_smul,zero_smul,add_zero]
  have hPX : P X = 0 := by rw [hP,hs n X,hXn,h.kX,zero_smul,zero_smul,add_zero]
  have hPY : P Y = 0 := by rw [hP,hs n Y,hYn,h.kY,zero_smul,zero_smul,add_zero]
  have hBP (w : SpaceTimeModel) : B k (P w) = B k w := by
    rw [hP,map_add,map_smul,map_smul,hk,hkn,smul_zero,smul_eq_mul,mul_one,zero_add]
  have hC (w : SpaceTimeModel) : C w = A w - κ • P w := rfl
  have hCk : C k = 0 := by rw [hC,hAk,hPk,sub_self]
  have hPerp (w : SpaceTimeModel) : B k (C w) = 0 := by
    rw [hC,map_sub,map_smul,smul_eq_mul,hBP,hs k (A w),hSelf w k,hAk,map_smul,
      smul_apply,smul_eq_mul,sub_self]
  have hTraceC := h.trace_eq hs hk ht C hCk hPerp
  rw [hC X,hC Y,hPX,hPY,smul_zero,sub_zero,sub_zero] at hTraceC
  have hTraceP : axisTrace P = 2 := by
    unfold axisTrace
    simp only [hP,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Finset.sum_add_distrib]
    have h1 := axisTrace_pair B (LinearMap.id : SpaceTimeModel →ₗ[ℝ] SpaceTimeModel) n k
    have h2 := axisTrace_pair B (LinearMap.id : SpaceTimeModel →ₗ[ℝ] SpaceTimeModel) k n
    simp only [LinearMap.id_apply,hs n k,hkn] at h1 h2
    linarith only [h1,h2]
  have hRead : axisTrace C = axisTrace A - κ*axisTrace P := by
    unfold axisTrace
    simp only [hC,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,Finset.sum_sub_distrib,Finset.mul_sum]
  rw [hRead,hTraceP] at hTraceC
  linarith only [hTraceC]

end
end EMClassification
#print axioms EMClassification.horizon_pregeodesic_trace_screen
