import CHRONOLOGY_FIXED_CONE_GEOMETRY_R4
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace EMClassification

/-- The fixed time coordinate cannot vanish on a nonzero causal vector
in the same near-Lorentz chart. This extends the older timelike test to
the actual null directions needed for strong-causality compact length. -/
theorem actualNearFrameCausal_time_ne_zero
    (B : SpaceTimeModel →L[ℝ] SpaceTimeModel →L[ℝ] ℝ)
    (η : ℝ) (hη : η^2=1)
    (hB : ∀ u v, |B u v-chronologyFlatForm u v| ≤ (1/4)*‖u‖*‖v‖)
    (w : SpaceTimeModel) (hn : w ≠ 0) (hw : B w w ≤ 0) :
    chronologyFixedTimeForm η w ≠ 0 := by
  intro hτ
  rw [chronologyFixedTimeForm_eval] at hτ
  have hηn : η ≠ 0 := by
    intro he
    rw [he] at hη
    norm_num at hη
  have hw₀ := (mul_eq_zero.mp hτ).resolve_left hηn
  have hN := chronologyFixedTime_spatialSquare w
  have hflat : chronologyFlatForm w w = ‖w‖^2 := by
    rw [hw₀] at hN
    simp only [zero_pow (by decide : 2 ≠ 0),zero_add] at hN
    simp [chronologyFlatForm,hw₀,hN,pow_two]
  have hprice := (abs_le.mp (hB w w)).1
  rw [hflat] at hprice
  have hnorm : 0 < ‖w‖ := norm_pos_iff.mpr hn
  nlinarith only [hprice,hw,sq_pos_of_pos hnorm]

theorem actualNearFrameCausal_speed_le
    (B : SpaceTimeModel →L[ℝ] SpaceTimeModel →L[ℝ] ℝ)
    (η : ℝ) (hη : η^2=1)
    (hB : ∀ u v, |B u v-chronologyFlatForm u v| ≤ (1/4)*‖u‖*‖v‖)
    (w : SpaceTimeModel) (hw : B w w ≤ 0)
    (hτ : 0 < chronologyFixedTimeForm η w) :
    ‖w‖ ≤ 2*chronologyFixedTimeForm η w := by
  let b := chronologyFixedTimeForm η w
  let z := b⁻¹ • w
  have htime : chronologyFixedTimeForm η z = 1 := by
    simp only [z,map_smul,smul_eq_mul]
    exact inv_mul_cancel₀ hτ.ne'
  have hcausal : B z z ≤ 0 := by
    simp only [z,map_smul,smul_apply,smul_eq_mul]
    have h := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b⁻¹) hw
    nlinarith only [h]
  have hn := (chronologyNearFrame_normalized_square_and_pair B η hη hB z htime hcausal).1
  have hz : ‖z‖ ≤ 2 := by
    by_contra! h
    nlinarith only [h,hn,sq_nonneg (‖z‖-2)]
  have h : b • z = w := by
    change b • (b⁻¹ • w)=w
    rw [smul_smul,mul_inv_cancel₀ hτ.ne',one_smul]
  calc
    ‖w‖ = ‖b • z‖ := congrArg norm h.symm
    _ = b*‖z‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hτ]
    _ ≤ b*2 := mul_le_mul_of_nonneg_left hz hτ.le
    _ = 2*chronologyFixedTimeForm η w := mul_comm _ _

/-- Extend the genuine time positivity from future timelike to future
causal directions without altering the original cone. A small positive
multiple of the same original future direction produces a timelike
test vector; strict nonvanishing excludes θ=0. -/
theorem actualNearFrameCausal_futureTime_pos
    (B : SpaceTimeModel →L[ℝ] SpaceTimeModel →L[ℝ] ℝ)
    (η : ℝ) (hη : η^2=1) (V w : SpaceTimeModel)
    (hB : ∀ u v, |B u v-chronologyFlatForm u v| ≤ (1/4)*‖u‖*‖v‖)
    (hSym : ∀ u v, B u v=B v u) (hV : B V V < 0)
    (hw : B w w ≤ 0) (hwV : B w V < 0)
    (hTimelike : ∀ u, B u u < 0 ∧ B u V < 0 → 0 < chronologyFixedTimeForm η u) :
    0 < chronologyFixedTimeForm η w := by
  have hn : w ≠ 0 := by
    intro hh
    simp [hh] at hwV
  have hnτ := actualNearFrameCausal_time_ne_zero B η hη hB w hn hw
  let T := chronologyFixedTimeForm η
  have hTV : 0 < T V := hTimelike V ⟨hV,hV⟩
  by_contra! h
  have hnT : T w < 0 := lt_of_le_of_ne h hnτ
  let a := -T w/(2*T V)
  have ha : 0 < a := div_pos (neg_pos.mpr hnT) (mul_pos (by norm_num) hTV)
  let u := w+a • V
  have hUV : B u V < 0 := by
    change B (w+a • V) V < 0
    simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
    linarith only [hwV,mul_neg_of_pos_of_neg ha hV]
  have hUU : B u u < 0 := by
    change B (w+a • V) (w+a • V) < 0
    simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,hSym V w]
    nlinarith only [hw,mul_neg_of_pos_of_neg ha hwV,
      mul_neg_of_pos_of_neg (sq_pos_of_pos ha) hV]
  have hp : 0 < T u := hTimelike u ⟨hUU,hUV⟩
  have hd : a*(2*T V) = -T w := div_mul_cancel₀ _ (ne_of_gt (mul_pos (by norm_num) hTV))
  change 0 < T (w+a • V) at hp
  simp only [map_add,map_smul,smul_eq_mul] at hp
  nlinarith only [hp,hd,hnT]

end EMClassification

open Set

namespace EMClassification

/-- When actual coefficients approach their frozen Lorentz form, an actual
causal vector is contained in a quantitatively nested fixed Lorentz cone. -/
theorem actualCausalFrozenCone_enclosure
    (η t S q : ℝ) (hE : -η*(t^2+S) ≤ q-(-t^2+S)) (hq : q≤0) :
    (1-η)*S ≤ (1+η)*t^2 := by
  nlinarith only [hE,hq]

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def actualFrozenCausalCone (T : E →L[ℝ] ℝ) (S : E →L[ℝ] F) (K : ℝ) : Set E :=
  {u | 0 ≤ T u ∧ ‖S u‖ ≤ K*(T u)}

theorem actualFrozenCausalCone_convex
    (T : E →L[ℝ] ℝ) (S : E →L[ℝ] F) (K : ℝ) :
    Convex ℝ (actualFrozenCausalCone T S K) := by
  intro u hu v hv a b ha hb _
  change 0 ≤ T (a • u+b • v) ∧ ‖S (a • u+b • v)‖ ≤ K*T (a • u+b • v)
  simp only [map_add,map_smul,smul_eq_mul]
  refine ⟨add_nonneg (mul_nonneg ha hu.1) (mul_nonneg hb hv.1),?_⟩
  have ht := norm_add_le (a • S u) (b • S v)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg ha,abs_of_nonneg hb] at ht
  have hu' := mul_le_mul_of_nonneg_left hu.2 ha
  have hv' := mul_le_mul_of_nonneg_left hv.2 hb
  nlinarith only [ht,hu',hv']

end EMClassification

#print axioms EMClassification.actualNearFrameCausal_time_ne_zero
#print axioms EMClassification.actualNearFrameCausal_speed_le
#print axioms EMClassification.actualNearFrameCausal_futureTime_pos
#print axioms EMClassification.actualCausalFrozenCone_enclosure
#print axioms EMClassification.actualFrozenCausalCone
#print axioms EMClassification.actualFrozenCausalCone_convex
