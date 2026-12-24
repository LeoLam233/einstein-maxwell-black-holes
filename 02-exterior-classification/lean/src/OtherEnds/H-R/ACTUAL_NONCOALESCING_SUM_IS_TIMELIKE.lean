import TOD2_NORM_ADAPTED_LORENTZ_MODEL_R3
import TOD6_OTHER_END_ACTUAL_TRANSLATION_TWO_NULL_GAP_SPACELIKE_R3
open scoped BigOperators
namespace EMClassification

/-- The sum of two distinct future normalized null directions is
timelike in the fixed limiting end frame. -/
theorem other_end_actual_two_distinct_screen_directions_give_timelike_sum
    (u v : SpaceModel) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hne : u ≠ v) :
    normLorentzPair (2,fun i : Ix3 => u i + v i) (2,fun i : Ix3 => u i + v i) < 0 := by
  have hU : ∑ i : Ix3,(u i)^2 = 1 := by
    rw [←EuclideanSpace.real_norm_sq_eq,hu]
    norm_num
  have hV : ∑ i : Ix3,(v i)^2 = 1 := by
    rw [←EuclideanSpace.real_norm_sq_eq,hv]
    norm_num
  have hGap : 0 < ∑ i : Ix3,(u i-v i)^2 := by
    have h := EuclideanSpace.real_norm_sq_eq (u-v)
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    change ‖u-v‖^2 = ∑ i : Ix3,(u i-v i)^2 at h
    rw [←h]
    positivity
  have hPar : (∑ i : Ix3,(u i+v i)^2)+(∑ i : Ix3,(u i-v i)^2) = 4 := by
    rw [←Finset.sum_add_distrib]
    calc
      _ = ∑ i : Ix3, (2*(u i)^2+2*(v i)^2) := Finset.sum_congr rfl (fun i _ => by ring)
      _ = _ := by rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,hU,hV]; norm_num
  dsimp only [normLorentzPair]
  simp_rw [←pow_two]
  linarith only [hGap,hPar]

end EMClassification
#print axioms EMClassification.other_end_actual_two_distinct_screen_directions_give_timelike_sum
