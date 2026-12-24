import GEODESIC_ACTUAL_RICCI_SCREEN_R2

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

def horizonGeneratorNullTransverseCorrection
    (B : ChartBilinear) (k n : SpaceTimeModel) : SpaceTimeModel :=
  n-(B n n/2) • k

theorem LightScreen.null_transverse_unique
    {B : ChartBilinear} {k X Y t : SpaceTimeModel} (h : LightScreen B k X Y)
    (hs : ∀ u v, B u v = B v u) (hNull : B k k = 0) (ht : B k t ≠ 0) :
    ∃! n : SpaceTimeModel, B k n = 1 ∧ B X n = 0 ∧ B Y n = 0 ∧ B n n = 0 := by
  obtain ⟨n,hkn,hXn,hYn⟩ := h.transverse hs ht
  let N := horizonGeneratorNullTransverseCorrection B k n
  have hN₁ : B k N = 1 := by
    unfold N horizonGeneratorNullTransverseCorrection
    rw [map_sub,map_smul,hNull,smul_zero,sub_zero,hkn]
  have hN₂ : B X N = 0 := by
    unfold N horizonGeneratorNullTransverseCorrection
    rw [map_sub,map_smul,(hs X k).trans h.kX,smul_zero,sub_zero,hXn]
  have hN₃ : B Y N = 0 := by
    unfold N horizonGeneratorNullTransverseCorrection
    rw [map_sub,map_smul,(hs Y k).trans h.kY,smul_zero,sub_zero,hYn]
  have hN₄ : B N N = 0 := by
    unfold N horizonGeneratorNullTransverseCorrection
    simp only [map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,hkn,(hs n k).trans hkn,hNull]
    ring
  refine ⟨N,⟨hN₁,hN₂,hN₃,hN₄⟩,?_⟩
  rintro N' ⟨hN'₁,hN'₂,hN'₃,hN'₄⟩
  have hS : B k (N'-N) = 0 := by rw [map_sub,hN'₁,hN₁,sub_self]
  have hD := h.decompose hs hNull hN₁ hN₂ hN₃ (N'-N) hS
  have hD₁ : B X (N'-N) = 0 := by rw [map_sub,hN'₂,hN₂,sub_self]
  have hD₂ : B Y (N'-N) = 0 := by rw [map_sub,hN'₃,hN₃,sub_self]
  let c := B N (N'-N)
  have hc : N' = N+c • k := by
    rw [hD₁,hD₂,zero_smul,zero_smul,add_zero,add_zero] at hD
    rw [← hD, add_comm,sub_add_cancel]
  rw [hc] at hN'₄
  simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul,hN₄,hN₁,
    (hs N k).trans hN₁,hNull,mul_zero,mul_one,zero_add,add_zero] at hN'₄
  have hc₀ : c = 0 := by linarith only [hN'₄]
  rw [hc,hc₀,zero_smul,add_zero]

end
end EMClassification
#print axioms EMClassification.LightScreen.null_transverse_unique
