import TOD4_GRAPH_ACTUAL_OUTER_SAME_HEIGHT_DILATION_WORDS_R2
import integration_tod3.RestActualRemainderHessianLogStep
import TOD4_GRAPH_ACTUAL_REST_CARTESIAN_WORD_MULTILINEAR_JET_R3

open Set Filter Function Metric
open scoped Topology BigOperators ContDiff
namespace EMClassification.Tod4
open EMClassification.Tod3.RestHarmonic
noncomputable section

/-- Finitely many actual Cartesian words from the same field have one
radius and one constant. The bound retains the original logarithm. -/
theorem actualOuter_finitely_many_original_cartesian_words_have_one_log_budget
    (f : SpaceModel→ℝ) (N k : ℕ)
    (W : ∀ I : List Ix3,I.length≤N→ restActualOrdinaryLogRate (restTrueCartesianIterated I f) (I.length+k)) :
    ∃ R≥2,∃ A≥0,∀ I : List Ix3,I.length≤N→∀ x : SpaceModel,R<‖x‖→
      |restTrueCartesianIterated I f x|≤A*((1+Real.log ‖x‖)/‖x‖^(I.length+k)) := by
  classical
  let J := Σ j : Fin (N+1),Fin j.val→Ix3
  let word : J→List Ix3 := fun j=>List.ofFn j.2
  have H (j : J) : restActualOrdinaryLogRate (restTrueCartesianIterated (word j) f)
      ((word j).length+k) := W _ (by
    rw [show (word j).length=j.1.val from List.length_ofFn]
    exact Nat.le_of_lt_succ j.1.isLt)
  choose R A A0 P using H
  let r := 2+∑ j : J,max (R j) 0
  let a := ∑ j : J,A j
  have r2 : 2≤r := le_add_of_nonneg_right (Finset.sum_nonneg (fun j _=>le_max_right (R j) 0))
  have a0 : 0≤a := Finset.sum_nonneg (fun j _=>A0 j)
  refine ⟨r,r2,a,a0,fun I IL x X=>?_⟩
  let j : J := ⟨⟨I.length,Nat.lt_succ_of_le IL⟩,I.get⟩
  have E : word j=I := List.ofFn_get I
  have ri : R j≤r :=
    (le_max_left _ _).trans ((Finset.single_le_sum (fun l _=>le_max_right (R l) 0)
      (Finset.mem_univ j)).trans (le_add_of_nonneg_left (by norm_num)))
  have ai : A j≤a := Finset.single_le_sum (fun l _=>A0 l) (Finset.mem_univ j)
  have Xr : 1≤‖x‖ := (by norm_num : (1:ℝ)≤2).trans (r2.trans X.le)
  have B := P j x (ri.trans_lt X)
  rw [E] at B
  exact B.trans (mul_le_mul_of_nonneg_right ai
    (div_nonneg (add_nonneg zero_le_one (Real.log_nonneg Xr)) (pow_nonneg (norm_nonneg _) _)))

/-- The zero/first/higher actual scaled slots of an original logarithmic
remainder on a fixed physical annulus keep the same radial power.
The true r/4 dilation contributes one power per derivative and no
unknown derivatives of the graph parameter. -/
theorem actualOuter_same_true_log_tail_scales_cartesian_words
    (f : SpaceModel→ℝ) (N k : ℕ) (R A : ℝ) (R2 : 2≤R) (A0 : 0≤A)
    (W : ∀ I : List Ix3,I.length≤N→∀ z : SpaceModel,R<‖z‖→
      |restTrueCartesianIterated I f z|≤A*((1+Real.log ‖z‖)/‖z‖^(I.length+k)))
    (reg : ContDiffOn ℝ ∞ f (restActualExteriorOpen R))
    (x y : SpaceModel) (Y : y∈ball (0:SpaceModel) 2) (X : 2*R<‖x‖)
    (I : List Ix3) (IK : I.length≤N) :
    |actualGraphIteratedAxisDerivative I
      (f∘actualGraphOuterDilation x (‖x‖/4)) y|≤
      ((2:ℝ)^(N+k+1)*A)*((1+Real.log ‖x‖)/‖x‖^k) := by
  let r := ‖x‖
  have r2 : 2≤r := by dsimp only [r] at *; linarith only [R2,X]
  have rp : 0<r := by linarith only [r2]
  let p := actualGraphOuterDilation x (r/4)
  have P (q : SpaceModel) (Q : q∈ball (0:SpaceModel) 2) :
      r/2≤‖p q‖∧‖p q‖≤2*r :=
    rest_actual_outer_affine_annulus_comparability x q rp Q
  have sub : MapsTo p (ball 0 2) (restActualExteriorOpen R) := fun q Q=>by
    change R<‖p q‖
    have G := (P q Q).1
    change 2*R<r at X
    linarith only [G,X]
  have J := actualGraph_outer_same_height_axis_words_scale x (r/4) 1 f (restActualExteriorOpen R)
    (ball 0 2) (rest_actual_exterior_isOpen R) isOpen_ball sub reg I Y
  have F : (fun y=>1*f (p y))=f∘p := by funext y; simp
  rw [F,one_mul] at J
  change |actualGraphIteratedAxisDerivative I (f∘p) y|≤_
  rw [J,abs_mul,abs_of_nonneg (pow_nonneg (by positivity : 0≤r/4) _)]
  rw [←actualOuter_rest_original_cartesian_words_are_same_words]
  have xP : R<‖p y‖ := sub Y
  have B := (W I IK (p y) xP).trans (mul_le_mul_of_nonneg_left
    (rest_actual_rescaled_annulus_log_rate_compare r ‖p y‖ r2 (P y Y).1 (P y Y).2 (I.length+k)) A0)
  have pP : (r/4)^I.length≤r^I.length := pow_le_pow_left₀ (by positivity) (by linarith only [rp]) _
  have sr' : 0≤(1+Real.log r)/r^k :=
    div_nonneg (add_nonneg zero_le_one (Real.log_nonneg ((by norm_num : (1:ℝ)≤2).trans r2)))
      (pow_nonneg rp.le _)
  have two : (2:ℝ)^(I.length+k+1)≤2^(N+k+1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    _≤r^I.length*(A*((2:ℝ)^(I.length+k+1)*((1+Real.log r)/r^(I.length+k)))) :=
      mul_le_mul pP B (abs_nonneg _) (pow_nonneg rp.le _)
    _=((2:ℝ)^(I.length+k+1)*A)*((1+Real.log r)/r^k) := by
      rw [pow_add]
      field_simp [rp.ne']
      ; ring
    _≤_ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right two A0) sr'

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_finitely_many_original_cartesian_words_have_one_log_budget
#print axioms EMClassification.Tod4.actualOuter_same_true_log_tail_scales_cartesian_words
