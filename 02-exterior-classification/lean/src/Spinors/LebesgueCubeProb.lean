import integration_tod3.SpinProductVariance
import integration_tod3.SpinMeshActual
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Original Lebesgue weighting for the actual cube-cell
oscillation. Normalized probability means are just the true
Lebesgue means; the h² coefficient is not hidden in a marginal. -/
namespace EMClassification.Tod3.SpinCompactness
open MeasureTheory Set
noncomputable section

def intervalCellProb (a b : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (b-a))⁻¹ • (volume.restrict (Ioc a b))

theorem actual_intervalCell_isProbability {a b : ℝ} (h : a<b) :
    IsProbabilityMeasure (intervalCellProb a b) := by
  constructor
  unfold intervalCellProb
  simp only [Measure.smul_apply,Measure.restrict_apply_univ,Real.volume_Ioc,smul_eq_mul]
  exact ENNReal.inv_mul_cancel ((ENNReal.ofReal_pos.mpr (sub_pos.mpr h)).ne') ENNReal.ofReal_ne_top

theorem actual_intervalCell_average {a b : ℝ} (h : a<b) (F : ℝ→ℝ) :
    (∫ t,F t ∂intervalCellProb a b)=(b-a)⁻¹*(∫ t in Ioc a b,F t) := by
  unfold intervalCellProb
  rw [integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal (sub_nonneg.mpr h.le),smul_eq_mul]

theorem actual_intervalCell_consumption {a b : ℝ} (h : a<b) (F : ℝ→ℝ) :
    (b-a)*(∫ t in Ioc a b,F t)=(b-a)^2*(∫ t,F t ∂intervalCellProb a b) := by
  rw [actual_intervalCell_average h]
  field_simp [ne_of_gt (sub_pos.mpr h)]

theorem actual_intervalCell_ae {a b : ℝ} :
    ∀ᵐ t ∂intervalCellProb a b,t∈Icc a b := by
  have h : ∀ᵐ t ∂volume.restrict (Ioc a b),t∈Ioc a b :=
    ae_restrict_mem measurableSet_Ioc
  have h' : ∀ᵐ t ∂volume.restrict (Ioc a b),t∈Icc a b :=
    h.mono (fun _ ht=>⟨ht.1.le,ht.2⟩)
  unfold intervalCellProb
  have E := ae_iff.mp h'
  exact ae_iff.mpr (by rw [Measure.smul_apply,E,smul_zero])

#print axioms actual_intervalCell_isProbability
#print axioms actual_intervalCell_average
#print axioms actual_intervalCell_consumption
#print axioms actual_intervalCell_ae
end
end EMClassification.Tod3.SpinCompactness

