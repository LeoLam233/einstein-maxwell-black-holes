import GEODESIC_ACTUAL_RICCI_SCREEN_R2

namespace EMClassification
noncomputable section

/-- A null vector in the actual null tangent hyperplane lies in
its radical. Applied to the raised Maxwell null contraction,
this is the algebra behind vanishing pullback on the whole sheet. -/
theorem horizon_null_radical_of_zero_square
    (B : ChartBilinear) (k X Y W : SpaceTimeModel)
    (h : LightScreen B k X Y) (hSym : ∀ a b, B a b = B b a)
    (hk : B k k = 0) {t : SpaceTimeModel} (ht : B k t ≠ 0)
    (hW : B k W = 0) (hWW : B W W = 0) :
    ∀ v, B k v = 0 → B W v = 0 := by
  obtain ⟨n,hkn,hXn,hYn⟩ := h.transverse hSym ht
  have he := h.decompose hSym hk hkn hXn hYn W hW
  have hx : B X W = 0 ∧ B Y W = 0 := by
    have hh := congrArg (fun w => B w W) he
    simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,hWW,hW,mul_zero,zero_add] at hh
    have h₁ := sq_nonneg (B X W)
    have h₂ := sq_nonneg (B Y W)
    constructor
    · by_contra hn
      have hp := sq_pos_of_ne_zero hn
      nlinarith only [hh,hp,h₂]
    · by_contra hn
      have hp := sq_pos_of_ne_zero hn
      nlinarith only [hh,hp,h₁]
  intro v hv
  have he' : W = B n W • k := he.trans (by simp only [hx.1,hx.2,zero_smul,add_zero])
  calc
    B W v = B (B n W • k) v := congrArg (fun a => B a v) he'
    _ = 0 := by rw [map_smul,smul_apply,smul_eq_mul,hv,mul_zero]

end
end EMClassification
#print axioms EMClassification.horizon_null_radical_of_zero_square

