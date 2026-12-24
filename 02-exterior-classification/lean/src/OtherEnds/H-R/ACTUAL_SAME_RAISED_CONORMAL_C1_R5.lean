import TOD6_OTHER_END_ACTUAL_SAME_RAISED_CONORMAL_UNIT_METRIC_R3
open Set Filter
open scoped Topology ContDiff BigOperators Matrix
namespace EMClassification
noncomputable section

theorem other_end_actual_conormal_length_same_three_slots
    (I : SpaceModel → Matrix Ix3 Ix3 ℝ) (f : SpaceModel → ℝ) (x : SpaceModel) :
    otherEndWrittenConormalLength I f x = Real.sqrt
      (∑ i : Ix3, fderiv ℝ f x (endUnitAxis i) *
        ∑ j : Ix3, I x i j * fderiv ℝ f x (endUnitAxis j)) := by
  let q := otherEndWrittenRaisedConormal I f x
  unfold otherEndWrittenConormalLength
  congr 1
  let d := fderiv ℝ f x
  change d q = _
  have h := congrArg d (sum_smul_endUnitAxis q)
  calc
    d q = ∑ i : Ix3, q i * d (endUnitAxis i) := by
      simpa only [map_sum,map_smul,smul_eq_mul] using h.symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_comm]
      rfl

/-- Smoothness of the canonical normalized vector, rather than a
componentwise smooth unrelated extension. -/
theorem other_end_actual_written_unit_conormal_C1_same_normal
    (I : SpaceModel → Matrix Ix3 Ix3 ℝ) (f : SpaceModel → ℝ) (x : SpaceModel)
    (hI : ∀ i j, ContDiffAt ℝ 1 (fun y => I y i j) x)
    (hF : ContDiffAt ℝ 2 f x)
    (hQ : 0 < ∑ i : Ix3, fderiv ℝ f x (endUnitAxis i) *
      ∑ j : Ix3, I x i j * fderiv ℝ f x (endUnitAxis j)) :
    ContDiffAt ℝ 1 (otherEndWrittenUnitConormal I f) x := by
  classical
  let q := otherEndWrittenUnitConormal I f
  have hSlot (i : Ix3) : ContDiffAt ℝ 1 (fun y => q y i) x := by
    have h := other_end_actual_written_normalized_cut_slots_C1 I f x hI hF hQ i
    have heq : (fun y => q y i) = (fun y =>
        (∑ j : Ix3, I y i j * fderiv ℝ f y (endUnitAxis j)) /
          Real.sqrt (∑ k : Ix3, fderiv ℝ f y (endUnitAxis k) *
            ∑ j : Ix3, I y k j * fderiv ℝ f y (endUnitAxis j))) := by
      funext y
      change (otherEndWrittenConormalLength I f y)⁻¹ *
        (∑ j : Ix3, I y i j * fderiv ℝ f y (endUnitAxis j)) = _
      rw [other_end_actual_conormal_length_same_three_slots,div_eq_inv_mul]
    rwa [heq]
  have hSum (J : Finset Ix3) :
      ContDiffAt ℝ 1 (fun y => ∑ i ∈ J, q y i • endUnitAxis i) x := by
    induction J using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using
        (contDiffAt_const (c:=(0:SpaceModel)) : ContDiffAt ℝ 1 (fun _ : SpaceModel => (0:SpaceModel)) x)
    | @insert i J hi h =>
      have hh : ContDiffAt ℝ 1 (fun y => q y i • endUnitAxis i) x := (hSlot i).smul contDiffAt_const
      simpa only [Finset.sum_insert hi] using hh.add h
  have heq : (fun y => ∑ i : Ix3, q y i • endUnitAxis i) = q := funext (fun y => sum_smul_endUnitAxis (q y))
  change ContDiffAt ℝ 1 q x
  rw [←heq]
  exact hSum Finset.univ

end
end EMClassification
#print axioms EMClassification.other_end_actual_conormal_length_same_three_slots
#print axioms EMClassification.other_end_actual_written_unit_conormal_C1_same_normal
