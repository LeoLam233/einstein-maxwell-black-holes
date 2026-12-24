import TOD6_HORIZON_NULL_RADICAL_R3
import DOC_ACTUAL_NULL_ENERGY_CORE_R2

open Matrix Set Function
open scoped BigOperators
namespace EMClassification
noncomputable section

/-- Exact physical Maxwell contraction on a null sheet given
zero null stress. Uses the original inverse metric and the
actual alternating two-tensor, not a proxy norm. -/
theorem horizon_writtenMaxwell_null_pullback_zero
    (G F : Cov2) (z k X Y t : SpaceTimeModel)
    (hG : IsUnit (G z).det)
    (hS : LightScreen (chartB G z) k X Y)
    (hSym : ∀ a b, chartB G z a b = chartB G z b a)
    (hT : chartB G z k t ≠ 0)
    (hNull : chartB G z k k = 0)
    (hAlt : chartB F z k k = 0)
    (hZero : (fun i => k i) ⬝ᵥ (Matrix.of (emStress G F z) *ᵥ (fun i => k i)) = 0) :
    ∀ v, chartB G z k v = 0 → chartB F z k v = 0 := by
  let c : Ix4 → ℝ := fun i => k i
  let s : Ix4 → ℝ := (F z)ᵀ *ᵥ c
  let W : SpaceTimeModel := WithLp.toLp 2 ((G z)⁻¹ *ᵥ s)
  let a : Ix4 → ℝ := fun i => W i
  have hGold : G z *ᵥ a = s := by
    change G z *ᵥ ((G z)⁻¹ *ᵥ s) = s
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hG,Matrix.one_mulVec]
  have hRead (P : Cov2) (u v : SpaceTimeModel) :
      chartB P z u v = (fun i => u i) ⬝ᵥ (P z *ᵥ (fun i => v i)) := by
    rw [chartB_eval,dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    change (∑ j, P z i j*(u i*v j)) = u i*∑ j, P z i j*v j
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hPull (v : SpaceTimeModel) : chartB G z v W = chartB F z k v := by
    rw [hRead,hRead]
    change (fun i => v i) ⬝ᵥ ((G z) *ᵥ a) = c ⬝ᵥ (F z *ᵥ (fun i => v i))
    rw [hGold,show s = (F z)ᵀ *ᵥ c from rfl,Matrix.mulVec_transpose,dotProduct_comm,
      ← Matrix.dotProduct_mulVec]
  have hkW := (hPull k).trans hAlt
  have hWW : chartB G z W W = 0 := by
    have hN : c ⬝ᵥ (G z *ᵥ c) = 0 := (hRead G k k).symm.trans hNull
    have hQ := (emStress_shadow_on_null G F z c hN).symm.trans hZero
    rw [hRead]
    change a ⬝ᵥ (G z *ᵥ a) = 0
    rw [hGold,dotProduct_comm]
    exact hQ
  exact fun v hv => (hPull v).symm.trans
    ((hSym v W).trans (horizon_null_radical_of_zero_square (chartB G z) k X Y W
      hS hSym hNull hT hkW hWW v hv))

end
end EMClassification
#print axioms EMClassification.horizon_writtenMaxwell_null_pullback_zero

