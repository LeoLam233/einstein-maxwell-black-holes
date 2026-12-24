import TOD4_MAXIMAL_FILLING_SHIFT_R2

/-! Smooth interpolation of the actual lapse squared, positive
spatial metric and shift is equivalent to a time-oriented ADM
metric. Both original endpoint metrics are recovered exactly.
The interpolation can be used in the physical ratio bands without
an artificial signature assumption there. -/
namespace EMClassification.Tod4
open Set Filter Function ContinuousLinearMap
open scoped Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def actualFillingMixSpatial (H K : E→L[ℝ]E→L[ℝ]ℝ) (s : ℝ) : E→L[ℝ]E→L[ℝ]ℝ :=
  (1-s) • H+s • K

def actualFillingMixShift (Z W : E) (s : ℝ) : E :=
  (1-s) • Z+s • W

def actualFillingMixSquaredLapse (a b s : ℝ) : ℝ :=
  (1-s)*a+s*b

def actualFillingMixMetric (a b : ℝ) (H K : E→L[ℝ]E→L[ℝ]ℝ) (Z W : E)
    (s : ℝ) (U V : ℝ×E) : ℝ :=
  filledADMShiftPair (Real.sqrt (actualFillingMixSquaredLapse a b s))
    (actualFillingMixSpatial H K s) (actualFillingMixShift Z W s) 1 U V

theorem actualFilling_mix_ADM_time_and_spatial_signature
    (a b : ℝ) (H K : E→L[ℝ]E→L[ℝ]ℝ) (Z W : E) (s : ℝ)
    (ha : 0<a) (hb : 0<b) (hs₀ : 0≤s) (hs₁ : s≤1)
    (hH : ∀ Y : E,Y≠0→0<H Y Y) (hK : ∀ Y : E,Y≠0→0<K Y Y) :
    let q := actualFillingMixSquaredLapse a b s
    let z := actualFillingMixShift Z W s
    let g := actualFillingMixMetric a b H K Z W s
    0<q ∧ (∀ U,g (1,-z) U=(-q)*U.1) ∧
      g (1,-z) (1,-z)= -q ∧ (∀ Y : E,Y≠0→0<g (0,Y) (0,Y)) := by
  intro q z g
  have h₁ : 0≤1-s := sub_nonneg.mpr hs₁
  have pos (a b : ℝ) (a₀ : 0<a) (b₀ : 0<b) : 0<(1-s)*a+s*b := by
    by_cases e : s=0
    · simpa only [e,sub_zero,one_mul,zero_mul,add_zero] using a₀
    · exact add_pos_of_nonneg_of_pos (mul_nonneg h₁ a₀.le)
        (mul_pos (lt_of_le_of_ne hs₀ (Ne.symm e)) b₀)
  have q₀ : 0<q := pos a b ha hb
  have row (U : ℝ×E) : g (1,-z) U=(-q)*U.1 := by
    change filledADMShiftPair (Real.sqrt q) (actualFillingMixSpatial H K s) z 1 (1,-z) U=_
    simp only [filledADMShiftPair,mul_one,one_mul,one_smul,neg_add_cancel,map_zero,_root_.zero_apply,add_zero,
      Real.sq_sqrt q₀.le]
    ring
  refine ⟨q₀,row,?_,?_⟩
  · simpa only [mul_one] using row (1,-z)
  · intro Y Y₀
    unfold g actualFillingMixMetric filledADMShiftPair actualFillingMixSpatial
    simp only [mul_zero,zero_smul,add_zero,neg_zero,zero_add,add_apply,smul_apply,smul_eq_mul]
    exact pos (H Y Y) (K Y Y) (hH Y Y₀) (hK Y Y₀)

theorem actualFilling_mix_ADM_recovers_same_endpoint_metrics
    (a b : ℝ) (H K : E→L[ℝ]E→L[ℝ]ℝ) (Z W : E) (U V : ℝ×E) :
    actualFillingMixMetric a b H K Z W 0 U V=filledADMShiftPair (Real.sqrt a) H Z 1 U V ∧
      actualFillingMixMetric a b H K Z W 1 U V=filledADMShiftPair (Real.sqrt b) K W 1 U V := by
  constructor <;> simp only [actualFillingMixMetric,actualFillingMixSquaredLapse,actualFillingMixSpatial,
    actualFillingMixShift,sub_zero,one_mul,zero_mul,add_zero,sub_self,zero_add,one_smul,zero_smul] <;>
    simp [filledADMShiftPair,add_apply,smul_apply]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_mix_ADM_time_and_spatial_signature
#print axioms EMClassification.Tod4.actualFilling_mix_ADM_recovers_same_endpoint_metrics