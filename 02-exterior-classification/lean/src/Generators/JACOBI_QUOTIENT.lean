import GEODESIC_ACTUAL_LEG_TRANSPORT_R2

open Set
open scoped Topology
namespace EMClassification
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def horizonScreenQuotientRead (L : E) (α : E →L[ℝ] ℝ) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - α.smulRight L

theorem horizon_screen_quotient_read (L v : E) (α : E →L[ℝ] ℝ) :
    horizonScreenQuotientRead L α v = v - α v • L := by
  rfl

theorem horizon_screen_quotient_zero_iff (L v : E) (α : E →L[ℝ] ℝ) (h : α L = 1) :
    horizonScreenQuotientRead L α v = 0 ↔ ∃ c : ℝ, v = c • L := by
  rw [horizon_screen_quotient_read,sub_eq_zero]
  constructor
  · intro hv
    exact ⟨α v,hv⟩
  · rintro ⟨c,rfl⟩
    rw [map_smul,smul_eq_mul,h,mul_one]

theorem horizon_screen_quotient_transport (L v : E) (α : E →L[ℝ] ℝ) (h : α L = 1)
    (A : E →L[ℝ] E) (hA : ∃ c : ℝ, A L = c • L) :
    horizonScreenQuotientRead L α (A v) =
      horizonScreenQuotientRead L α (A (horizonScreenQuotientRead L α v)) := by
  let P := horizonScreenQuotientRead L α
  have hAL : P (A L) = 0 := (horizon_screen_quotient_zero_iff L _ α h).mpr hA
  change P (A v) = P (A (P v))
  conv_rhs => rw [show P v = v-α v • L from horizon_screen_quotient_read L v α]
  rw [map_sub,map_smul,map_sub,map_smul,hAL,smul_zero,sub_zero]

theorem horizon_screen_quotient_jacobi_eq
    (L : E) (α : E →L[ℝ] ℝ) (h : α L = 1) (A : ℝ → E →L[ℝ] E)
    (J U : ℝ → E) (t : ℝ)
    (hA : ∃ c : ℝ, A t L = c • L)
    (hJ : HasDerivAt J (U t) t) (hU : HasDerivAt U (A t (J t)) t) :
    let P := horizonScreenQuotientRead L α
    HasDerivAt (P ∘ J) (P (U t)) t ∧
    HasDerivAt (P ∘ U) ((P.comp (A t)) ((P ∘ J) t)) t := by
  dsimp only
  let P := horizonScreenQuotientRead L α
  refine ⟨P.hasFDerivAt.comp_hasDerivAt t hJ,?_⟩
  have hp := P.hasFDerivAt.comp_hasDerivAt t hU
  rw [horizon_screen_quotient_transport L (J t) α h (A t) hA] at hp
  exact hp

end
end EMClassification
#print axioms EMClassification.horizon_screen_quotient_jacobi_eq
