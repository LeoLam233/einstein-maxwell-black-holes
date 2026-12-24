import TOD4_TOD5_S1_ACTUAL_THE_FOUR_REAL_PRODUCT_COLUMNS_PAY_THE_FULL_BILINEAR_METRIC_LIPSCHITZ_BOUND_R4
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
namespace EMClassification.Tod4
open Set Filter Function Topology Metric
open scoped Topology ContDiff
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 6600000 in
/-- After the true signed second-clock deformation, the word
"weak" refers to the actual closed Lipschitz graph, including
corners. There is no need to extend the original height
beyond the physical closed visible screen before the
translated convolution. -/
theorem actualS1_the_original_closed_lipschitz_screen_retains_its_lipschitz_price_after_any_single_smooth_native_displacement
    (S : Set E) (s : E→ℝ) (L : NNReal) (sL : LipschitzOnWith L s S)
    (K : Set (ℝ×E)) (KC : IsCompact K) (KV : Convex ℝ K)
    (compose : ∀ x∈S,(s x,x)∈K)
    (d : (ℝ×E)→ℝ) (dS : ∀ q∈K,ContDiffAt ℝ ∞ d q) :
    ∃ B : NNReal,∀ ε : ℝ,
      LipschitzOnWith (L+(Real.toNNReal |ε|)*B*(L+1)) (fun x=>s x+ε*d (s x,x)) S := by
  let j (x : E) := (s x,x)
  have jL : LipschitzOnWith (L+1) j S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x X y Y
    rw [dist_eq_norm]
    change max ‖s x-s y‖ ‖x-y‖≤((L:ℝ)+1)*dist x y
    have H := sL.dist_le_mul x X y Y
    rw [dist_eq_norm (s x) (s y)] at H
    refine max_le (H.trans ?_) ?_
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg
    · rw [←dist_eq_norm]
      exact (one_mul (dist x y)).symm.trans_le
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left L.property) dist_nonneg)
  have bC : ContinuousOn (fun q=>‖fderiv ℝ d q‖) K :=
    fun q Q=>(((dS q Q).fderiv_right (m:=∞) (by simp)).continuousAt.norm).continuousWithinAt
  obtain ⟨a,A⟩ := KC.bddAbove_image bC
  let B : NNReal := ⟨max a 0,le_max_right _ _⟩
  have dL : LipschitzOnWith B d K := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x X y Y
    rw [dist_eq_norm,dist_eq_norm]
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun q Q=>(dS q Q).differentiableAt (by simp))
      (fun q Q=>(A ⟨q,Q,rfl⟩).trans (le_max_left a (0:ℝ))) KV Y X
  refine ⟨B,fun ε=>LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x X y Y
  have sB := sL.dist_le_mul x X y Y
  have jB := jL.dist_le_mul x X y Y
  have dB := dL.dist_le_mul (j x) (compose x X) (j y) (compose y Y)
  rw [Real.dist_eq] at sB dB ⊢
  have aB : |ε*(d (j x)-d (j y))|≤|ε| * ((B:ℝ)*(((L:ℝ)+1)*dist x y)) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (dB.trans (mul_le_mul_of_nonneg_left jB B.property)) (abs_nonneg _)
  change |s x+ε*d (j x)-(s y+ε*d (j y))|≤_
  rw [show s x+ε*d (j x)-(s y+ε*d (j y))=(s x-s y)+ε*(d (j x)-d (j y)) by ring]
  calc
    _≤|s x-s y|+|ε*(d (j x)-d (j y))| := abs_add_le _ _
    _≤(L:ℝ)*dist x y+|ε| * ((B:ℝ)*(((L:ℝ)+1)*dist x y)) := add_le_add sB aB
    _=_ := by
      simp only [NNReal.coe_add,NNReal.coe_mul,NNReal.coe_one,Real.coe_toNNReal _ (abs_nonneg ε)]
      change (L:ℝ)*dist x y+|ε| * ((B:ℝ)*(((L:ℝ)+1)*dist x y))=
        ((L:ℝ)+|ε| * (B:ℝ)*((L:ℝ)+1))*dist x y
      ring

/-- The actual correction is indeed smooth on a receiving
product once the smooth base cutoff and the same written
second clock have been fixed. -/
theorem actualS1_the_same_native_signed_clock_and_actual_smooth_cutoff_define_their_own_smooth_displacement
    (O : Set (ℝ×E)) (A : Set E) (χ : E→ℝ) (w : (ℝ×E)→ℝ) (a : ℝ)
    (χS : ContDiffOn ℝ ∞ χ A) (wS : ContDiffOn ℝ ∞ w O)
    (domain : MapsTo Prod.snd O A) :
    ContDiffOn ℝ ∞ (fun q : ℝ×E=> -(χ q.2 * Real.sinh (a*w q))) O :=
  by
    have sH : ContDiff ℝ ∞ Real.sinh := by
      have Q : ContDiff ℝ ∞ (fun x : ℝ=>(Real.exp x-Real.exp (-x))/2) :=
        (Real.contDiff_exp.sub (Real.contDiff_exp.comp contDiff_id.neg)).div_const 2
      convert Q using 1
      funext x
      exact Real.sinh_eq x
    exact ((χS.comp contDiff_snd.contDiffOn domain).mul
      (sH.contDiffOn.comp (contDiffOn_const.mul wS) (fun _ _=>mem_univ _))).neg
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_the_original_closed_lipschitz_screen_retains_its_lipschitz_price_after_any_single_smooth_native_displacement
#print axioms EMClassification.Tod4.actualS1_the_same_native_signed_clock_and_actual_smooth_cutoff_define_their_own_smooth_displacement
