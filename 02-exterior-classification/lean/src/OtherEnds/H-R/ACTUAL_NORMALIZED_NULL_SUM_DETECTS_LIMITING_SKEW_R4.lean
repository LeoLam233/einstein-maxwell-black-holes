import TOD6_OTHER_END_ACTUAL_FIXED_NORMAL_ADAPTED_MATRIX_R3
import TOD6_OTHER_END_ACTUAL_SKEW_HODGE_SAME_ADAPTED_FRAME_ZERO
open scoped Matrix BigOperators
namespace EMClassification.Tod4
noncomputable section

/-- One fixed timelike limiting column detects the simultaneous
vanishing of the two-form and its dual. It need not be unit at first. -/
theorem other_end_actual_timelike_limit_column_detects_both_skew_forms
    (F : FourMatrix) (k : Ix4 → ℝ) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hSkew : ∀ i j, F i j = -F j i)
    (hk : normLorentzPair (k 0,fun i : Ix3 => k i.succ) (k 0,fun i : Ix3 => k i.succ) < 0)
    (hF : ∀ j, ∑ i, k i * F i j = 0)
    (hDual : ∀ j, ∑ i, k i * physicalPointDual ηLorentzFour F s i j = 0) : F = 0 := by
  let B := normLorentzPair (k 0,fun i : Ix3 => k i.succ) (k 0,fun i : Ix3 => k i.succ)
  let c := Real.sqrt (-B)
  have hc : 0 < c := Real.sqrt_pos.2 (neg_pos.mpr hk)
  have hcc : c*c = -B := Real.mul_self_sqrt (neg_nonneg.mpr hk.le)
  let n := fun i : Ix4 => c⁻¹ * k i
  have hN : normLorentzPair (n 0,fun i : Ix3 => n i.succ) (n 0,fun i : Ix3 => n i.succ) = -1 := by
    have hScale : normLorentzPair (n 0,fun i : Ix3 => n i.succ) (n 0,fun i : Ix3 => n i.succ) =
        c⁻¹ * c⁻¹ * B := by
      simp only [n,normLorentzPair,B,mul_add,Finset.mul_sum]
      congr 1 <;> ring
    rw [hScale,show B = -(c*c) by linarith only [hcc]]
    field_simp [hc.ne']
  obtain ⟨J,hJ,hMet,hCol⟩ := other_end_actual_normal_adapted_written_matrix n hN
  apply other_end_actual_same_adapted_time_column_detects_skew_and_dual ηLorentzFour F J s hs hJ hMet hSkew
  · intro j
    simp only [hCol,n,mul_assoc,←Finset.mul_sum,hF,mul_zero]
  · intro j
    simp only [hCol,n,mul_assoc,←Finset.mul_sum,hDual,mul_zero]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.other_end_actual_timelike_limit_column_detects_both_skew_forms
