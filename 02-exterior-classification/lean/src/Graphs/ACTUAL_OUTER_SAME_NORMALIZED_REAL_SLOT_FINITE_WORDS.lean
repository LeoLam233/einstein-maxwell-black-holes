import TOD4_GRAPH_ACTUAL_OUTER_SAME_RADIAL_MONOPOLE_SCALED_FINITE_WORDS_R3
import integration_tod3.RestActualOrdinaryRemainderInterior

open Set Filter Function Metric
open scoped Topology ContDiff BigOperators
namespace EMClassification.Tod4
open EMClassification.Tod3.RestHarmonic
noncomputable section

set_option maxHeartbeats 1200000 in
/-- An original r^-2 log remainder keeps uniformly bounded
derivatives after the exact fixed-centered annular normalization
r_center·f. Radius is frozen as a parameter in each real jet. -/
theorem actualOuter_same_normalized_log_remainder_has_uniform_native_words
    (f : SpaceModel→ℝ) (N : ℕ) (R B : ℝ) (R2 : 2≤R) (B0 : 0≤B)
    (W : ∀ I : List Ix3,I.length≤N→∀ z : SpaceModel,R<‖z‖→
      |restTrueCartesianIterated I f z|≤B*((1+Real.log ‖z‖)/‖z‖^(I.length+2)))
    (reg : ContDiffOn ℝ ∞ f (restActualExteriorOpen R))
    (x y : SpaceModel) (Y : y∈ball (0:SpaceModel) 2) (X : 2*R<‖x‖)
    (I : List Ix3) (IK : I.length≤N) :
    |actualGraphIteratedAxisDerivative I
      (fun z=>‖x‖*f (actualGraphOuterDilation x (‖x‖/4) z)) y| ≤ (2:ℝ)^(N+3)*B := by
  let r := ‖x‖
  let p := actualGraphOuterDilation x (r/4)
  have r2 : 2≤r := by dsimp only [r] at *; linarith only [X,R2]
  have r0 : 0<r := by linarith only [r2]
  have P (q : SpaceModel) (Q : q∈ball (0:SpaceModel) 2) :
      r/2≤‖p q‖∧‖p q‖≤2*r := rest_actual_outer_affine_annulus_comparability x q r0 Q
  have sub : MapsTo p (ball 0 2) (restActualExteriorOpen R) := fun q Q=>by
    change R<‖p q‖
    change 2*R<r at X
    linarith only [(P q Q).1,X]
  have J := actualGraph_outer_same_height_axis_words_scale x (r/4) r f (restActualExteriorOpen R)
    (ball 0 2) (rest_actual_exterior_isOpen R) isOpen_ball sub reg I Y
  change |actualGraphIteratedAxisDerivative I (fun z=>r*f (p z)) y|≤_
  rw [J,abs_mul,abs_of_pos (mul_pos r0 (pow_pos (by positivity) _)),
    ←actualOuter_rest_original_cartesian_words_are_same_words]
  have B' := (W I IK (p y) (sub Y)).trans (mul_le_mul_of_nonneg_left
    (rest_actual_rescaled_annulus_log_rate_compare r ‖p y‖ r2 (P y Y).1 (P y Y).2 (I.length+2)) B0)
  have pP : (r/4)^I.length≤r^I.length := pow_le_pow_left₀ (by positivity) (by linarith only [r0]) _
  have q0 : 0≤(1+Real.log r)/r :=
    div_nonneg (add_nonneg zero_le_one (Real.log_nonneg ((by norm_num : (1:ℝ)≤2).trans r2))) r0.le
  have q1 : (1+Real.log r)/r≤1 := by
    apply (div_le_iff₀ r0).mpr
    linarith only [Real.log_le_sub_one_of_pos r0]
  have two : (2:ℝ)^(I.length+2+1)≤2^(N+3) := pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    _≤(r*r^I.length)*(B*((2:ℝ)^(I.length+2+1)*((1+Real.log r)/r^(I.length+2)))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left pP r0.le) B' (abs_nonneg _) (by positivity)
    _=((2:ℝ)^(I.length+2+1)*B)*((1+Real.log r)/r) := by
      rw [pow_add]
      field_simp [r0.ne']
      ; ring
    _≤((2:ℝ)^(N+3)*B)*((1+Real.log r)/r) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right two B0) q0
    _≤_ := (mul_le_mul_of_nonneg_left q1 (by positivity)).trans_eq (mul_one _)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_same_normalized_log_remainder_has_uniform_native_words

