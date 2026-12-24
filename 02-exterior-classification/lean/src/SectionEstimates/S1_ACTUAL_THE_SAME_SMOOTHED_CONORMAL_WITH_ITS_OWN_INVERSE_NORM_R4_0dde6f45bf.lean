import TOD4_TOD5_S1_ACTUAL_THE_FIXED_ORIGINAL_CLOCK_TRANSITION_PRESERVES_THE_FULL_PHYSICAL_METRIC_AND_VERTICAL_COLUMN_R5
import TOD4_TOD5_S1_ACTUAL_THE_SAME_PHYSICAL_GRAPH_CONORMAL_TRANSFERS_THROUGH_ITS_TRUE_FIXED_CLOCK_TRANSVERSE_SWITCH

namespace EMClassification.Tod4
open Set Filter Function Topology Metric
open scoped Manifold Topology ContDiff
noncomputable section

set_option maxHeartbeats 3200000 in
/-- A normalized future cone bound at a given moved
physical height has the exact homogeneous form. This is
what allows a receiving chart to test a direction whose
norm is only comparable, rather than literally equal. -/
theorem actualS1_true_moved_conormal_margin_homogenizes_to_every_original_future_direction
    (B : ActualS1NativeProductMetric) (a : SpaceModel→L[ℝ]ℝ) (m : ℝ)
    (unit : ∀ v : ActualS1NativeProductModel,‖v‖=1→B v v≤0→B v (1,0)≤0→m≤v.1-a v.2) :
    ∀ v : ActualS1NativeProductModel,B v v≤0→B v (1,0)<0→m*‖v‖≤v.1-a v.2 := by
  intro v vc vf
  have nz : v≠0 := by
    intro J
    rw [J,map_zero] at vf
    exact (lt_irrefl _ vf)
  let b := ‖v‖⁻¹
  have b₀ : 0<b := inv_pos.mpr (norm_pos_iff.mpr nz)
  let w := b•v
  have wn : ‖w‖=1 := by
    rw [show w=b•v from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos b₀]
    exact inv_mul_cancel₀ (norm_pos_iff.mpr nz).ne'
  have sq : B w w ≤ 0 := by
    change B (b•v) (b•v)≤0
    simp only [map_smul,smul_apply,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos b₀.le (mul_nonpos_of_nonneg_of_nonpos b₀.le vc)
  have sign : B w (1,0)≤0 := by
    change B (b•v) (1,0)≤0
    simp only [map_smul,smul_apply,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos b₀.le vf.le
  have H := unit w wn sq sign
  change m≤b*v.1-a (b•v.2) at H
  rw [map_smul,smul_eq_mul,←mul_sub] at H
  have P := mul_le_mul_of_nonneg_right H (norm_nonneg v)
  have E : (b*(v.1-a v.2))*‖v‖=v.1-a v.2 := by
    rw [mul_comm (b*(v.1-a v.2)),←mul_assoc]
    rw [show ‖v‖*b=1 from mul_inv_cancel₀ (norm_pos_iff.mpr nz).ne',one_mul]
  exact P.trans_eq E

set_option maxHeartbeats 4300000 in
/-- A pulled approximate height in the receiving chart reads
the very same physical conormal. The cost of its metric-cone
margin is only a bound for the inverse of the actual written
transition derivative. The first clock stays unchanged. -/
theorem actualS1_the_same_local_smoother_has_one_quantitative_true_conormal_margin_in_its_receiving_chart
    (a : SpaceModel→SpaceModel) (u v : SpaceModel→ℝ) (x : SpaceModel)
    (A : DifferentiableAt ℝ a x) (V : DifferentiableAt ℝ v (a x))
    (trace : u=ᶠ[𝓝 x] v∘a)
    (B C : ActualS1NativeProductMetric) (m L : ℝ) (m₀ : 0≤m) (L₀ : 0<L) :
    let J := (ContinuousLinearMap.fst ℝ ℝ SpaceModel).prod
      ((fderiv ℝ a x).comp (ContinuousLinearMap.snd ℝ ℝ SpaceModel))
    ∀ I : ActualS1NativeProductModel→L[ℝ]ActualS1NativeProductModel,
      I.comp J=ContinuousLinearMap.id ℝ ActualS1NativeProductModel→‖I‖≤L→
      (∀ p q,B p q=C (J p) (J q))→
      (∀ p : ActualS1NativeProductModel,C p p≤0→C p (1,0)<0→
        m*‖p‖≤p.1-fderiv ℝ v (a x) p.2)→
      ∀ p : ActualS1NativeProductModel,‖p‖=1→B p p≤0→B p (1,0)<0→
        m/L≤p.1-fderiv ℝ u x p.2 := by
  intro J I inv iL metric M p unit pc pf
  have E : J (1,0)=(1,0) := by simp [J]
  have cap : ‖p‖≤L*‖J p‖ := by
    calc
      _=‖I (J p)‖ := by
        have I' := congrArg (fun F : ActualS1NativeProductModel→L[ℝ]ActualS1NativeProductModel=>F p) inv
        change I (J p)=p at I'
        rw [I']
      _≤‖I‖*‖J p‖ := I.le_opNorm _
      _≤L*‖J p‖ := mul_le_mul_of_nonneg_right iL (norm_nonneg _)
  have nc : C (J p) (J p)≤0 := (metric p p) ▸ pc
  have nf : C (J p) (1,0)<0 := by
    rw [←E,←metric]
    exact pf
  have H := M (J p) nc nf
  have W : (J p).1-fderiv ℝ v (a x) (J p).2=p.1-fderiv ℝ u x p.2 :=
    (actualS1_same_height_under_the_actual_fixed_clock_transverse_switch_has_the_same_conormal_on_the_written_moved_vector
      a u v x p.2 p.1 A V trace).symm
  rw [W] at H
  have L' : 1≤‖J p‖*L := by
    rw [unit,mul_comm] at cap
    exact cap
  have M' : 1/L≤‖J p‖ := (div_le_iff₀ L₀).mpr L'
  rw [show m/L=m*(1/L) by ring]
  exact (mul_le_mul_of_nonneg_left M' m₀).trans H

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_true_moved_conormal_margin_homogenizes_to_every_original_future_direction
#print axioms EMClassification.Tod4.actualS1_the_same_local_smoother_has_one_quantitative_true_conormal_margin_in_its_receiving_chart
