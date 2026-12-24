import TOD6_HORIZON_GENERATOR_NULL_TRANSVERSE_UNIQUE

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

theorem LightScreen.orthogonal_square_nonnegative
    {B : ChartBilinear} {k X Y N w : SpaceTimeModel} (h : LightScreen B k X Y)
    (hs : ∀ u v, B u v = B v u) (hNull : B k k = 0)
    (hN : B k N = 1) (hNX : B X N = 0) (hNY : B Y N = 0) (hw : B k w = 0) :
    0 ≤ B w w := by
  have hd := h.decompose hs hNull hN hNX hNY w hw
  rw [congrArg (fun v => B v w) hd]
  rw [map_add,map_add,add_apply,add_apply,map_smul,map_smul,map_smul,
    smul_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,smul_eq_mul,hw,mul_zero,zero_add]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

theorem LightScreen.normalized_null_transverse_past
    {B : ChartBilinear} {k X Y N T : SpaceTimeModel} (h : LightScreen B k X Y)
    (hs : ∀ u v, B u v = B v u) (hNull : B k k = 0)
    (hN : B k N = 1) (hNX : B X N = 0) (hNY : B Y N = 0) (hNN : B N N = 0)
    (hT : B T T < 0) (hTime : B k T < 0) :
    0 < B N T := by
  let w := T - B k T • N
  have hw : B k w = 0 := by
    unfold w
    rw [map_sub,map_smul,smul_eq_mul,hN,mul_one,sub_self]
  have hw₀ := h.orthogonal_square_nonnegative hs hNull hN hNX hNY hw
  have hExpand : B w w = B T T - 2*(B k T)*(B N T) := by
    unfold w
    simp only [map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,hs T N,hNN,mul_zero,sub_zero]
    ring
  rw [hExpand] at hw₀
  by_contra! hn
  have hp := mul_nonneg_of_nonpos_of_nonpos hTime.le hn
  linarith only [hw₀,hT,hp]

end
end EMClassification
#print axioms EMClassification.LightScreen.normalized_null_transverse_past
