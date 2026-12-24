import TOD4_GRAPH_ACTUAL_OUTER_SAME_RADIAL_MONOPOLE_SCALED_FINITE_WORDS_R3

open Set Filter Function Metric
open scoped Topology ContDiff BigOperators
namespace EMClassification.Tod4
open EMClassification.Tod3.RestHarmonic
noncomputable section

/-- The genuine unscaled Cartesian words of one mass pole have the
corresponding pure pointwise prices, keeping the original axis
words and the same radial coordinate. -/
theorem actualOuter_same_radial_monopole_has_all_physical_pure_rates
    (μ : ℝ) (I : List Ix3) :
    restActualOrdinaryPureRate (restTrueCartesianIterated I (restActualPureMonopole μ)) (I.length+1) := by
  obtain ⟨C,C0,P⟩ := actualOuter_same_scaled_radial_monopole_has_uniform_physical_words μ I.length
  refine ⟨1,C*4^I.length,by positivity,fun x X=>?_⟩
  let r := ‖x‖
  have r0 : 0<r := zero_lt_one.trans X
  have x0 : x≠0 := norm_pos_iff.mp r0
  let U := {y : SpaceModel | y≠0}
  have O : IsOpen U := isOpen_compl_singleton
  let f := restActualPureMonopole μ
  have FS : ContDiffOn ℝ ∞ f U :=
    fun y Y=>(rest_actual_pole_smooth_on_nonzero μ y Y).contDiffWithinAt
  have m : MapsTo (actualGraphOuterDilation x (r/4)) (ball (0:SpaceModel) 2) U := by
    intro y Y
    apply norm_pos_iff.mp
    exact (half_pos r0).trans_le (rest_actual_outer_affine_annulus_comparability x y r0 Y).1
  have b0 : (0:SpaceModel)∈ball 0 2 := mem_ball_self (by norm_num)
  have T := actualGraph_outer_same_height_axis_words_scale x (r/4) r f U (ball 0 2)
    O isOpen_ball m FS I b0
  have Q := P x x0 0 b0 I le_rfl
  change |actualGraphIteratedAxisDerivative I (fun z=>r*f (actualGraphOuterDilation x (r/4) z)) 0|≤C at Q
  rw [T] at Q
  change |r*(r/4)^I.length*actualGraphIteratedAxisDerivative I f (actualGraphOuterDilation x (r/4) 0)|≤C at Q
  rw [show actualGraphOuterDilation x (r/4) 0=x by simp [actualGraphOuterDilation]] at Q
  rw [abs_mul,abs_of_pos (mul_pos r0 (pow_pos (div_pos r0 (by norm_num)) _)),
    ←actualOuter_rest_original_cartesian_words_are_same_words] at Q
  have E : r*(r/4)^I.length=r^(I.length+1)/4^I.length := by
    rw [div_pow,pow_succ]
    ring
  rw [E] at Q
  change |restTrueCartesianIterated I f x|≤C*4^I.length/r^(I.length+1)
  apply (le_div_iff₀ (pow_pos r0 _)).mpr
  have L : 0<(4:ℝ)^I.length := by positivity
  have T := (div_le_iff₀ L).mp (show
    r^(I.length+1)*|restTrueCartesianIterated I f x|/4^I.length≤C by
      simpa only [div_mul_eq_mul_div] using Q)
  linarith only [T,mul_comm (r^(I.length+1)) |restTrueCartesianIterated I f x|]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_same_radial_monopole_has_all_physical_pure_rates

