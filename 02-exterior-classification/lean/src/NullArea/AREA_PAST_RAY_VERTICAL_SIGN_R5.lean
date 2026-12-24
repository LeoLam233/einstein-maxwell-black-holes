import DOC_ACTUAL_FAR_NORMAL_TIME_SIGN_R2
import DOC_ACTUAL_NULL_ENERGY_CORE_R2
import GEODESIC_ACTUAL_NORMAL_ENERGY

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

/-- The actual signed box vertical has strictly positive pairing with
the past-directed null tangent. Use a future timelike approximation
of its reverse and exclude zero by the same Lorentz metric. -/
theorem actualFutureCausal_pair_timelike_negative
    (g : MetricField M) (L : LorentzSignature g) (V : (x : M) → TVec x) (x : M)
    (hV : g x (V x) (V x) < 0) {u v : TVec x}
    (hu : FutureCausal g V x u) (hv : FutureTimelike g V x v) :
    g x u v < 0 := by
  let B := g x
  have hsym (a b : TVec x) : B a b = B b a := actualMetric_symmetry g L x a b
  have hpos (t : ℝ) (ht : 0 < t) : FutureTimelike g V x (u+t • V x) := by
    have h₁ : B u u ≤ 0 := hu.1
    have h₂ : B u (V x) < 0 := hu.2
    constructor
    · change B (u+t • V x) (u+t • V x) < 0
      simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul,hsym (V x) u]
      have ha := mul_neg_of_pos_of_neg ht h₂
      have hb := mul_neg_of_pos_of_neg ht hV
      nlinarith only [h₁,ha,mul_neg_of_pos_of_neg ht (add_neg h₂ hb)]
    · change B (u+t • V x) (V x) < 0
      simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul]
      exact add_neg hu.2 (mul_neg_of_pos_of_neg ht hV)
  have hle : B u v ≤ 0 := by
    by_contra! hbad
    let t := B u v / (2*(|B (V x) v|+1))
    have ht : 0 < t := div_pos hbad (by positivity)
    have hE : t * (|B (V x) v|+1) = B u v / 2 := by
      dsimp only [t]
      field_simp [show |B (V x) v|+1 ≠ 0 by positivity]
    have hLo := mul_le_mul_of_nonneg_left (neg_abs_le (B (V x) v)) ht.le
    have hNeg := actualFuturePair_negative g L V x _ _ hV (hpos t ht) hv
    change B (u+t • V x) v < 0 at hNeg
    simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul] at hNeg
    nlinarith only [hbad,ht,hE,hLo,hNeg]
  have hn : u ≠ 0 := by
    intro hz
    have h := hu.2
    simp [hz] at h
  have hne : B u v ≠ 0 := by
    intro h
    exact (not_lt_of_ge (actualLorentz_causalPerp_nonnegative g L x u v hn hu.1 h)) hv.1
  exact lt_of_le_of_ne hle hne

end EMClassification
#print axioms EMClassification.actualFutureCausal_pair_timelike_negative
