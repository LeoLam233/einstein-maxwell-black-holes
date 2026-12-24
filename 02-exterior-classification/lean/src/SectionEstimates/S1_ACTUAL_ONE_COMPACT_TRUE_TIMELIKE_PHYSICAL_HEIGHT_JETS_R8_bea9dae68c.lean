import TOD4_TOD5_S1_ACTUAL_THE_CANONICAL_WEAK_CUT_HEIGHT_IS_LOCALLY_LIPSCHITZ_ON_EVERY_TRUE_POSITIVE_GAP_SCREEN_R2
import TOD4_TOD5_S1_ACTUAL_TRUE_UNIFORM_FUTURE_COVECTOR_MARGIN_PAYS_STRICT_SPACELIKENESS_OF_THE_ACTUAL_SMOOTH_GRAPH_R3

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 2800000 in
/-- The same physical vertical and ambient metric pay the
slope bound on every genuine weakly spacelike graph tangent.
The argument includes null sheets and does not require either
endpoint of the selected visible interval to be genuinely
spacelike. -/
theorem actualS1_the_true_timelike_axis_and_physical_metric_pay_their_own_spacelike_height_slope_bound
    (g : (ℝ×E)→L[ℝ](ℝ×E)→L[ℝ]ℝ)
    (sym : ∀ v w,g v w=g w v)
    (l M : ℝ) (lp : 0<l) (M₀ : 0≤M) (gB : ‖g‖≤M)
    (Z : g (1,0) (1,0)≤ -l) (s : E→L[ℝ]ℝ)
    (nonneg : ∀ v,0≤g (s v,v) (s v,v)) :
    ‖s‖≤max 1 (3*M/l) := by
  apply s.opNorm_le_bound (zero_le_one.trans (le_max_left _ _))
  intro v
  let a := s v
  let p : ℝ×E := (1,0)
  let q : ℝ×E := (0,v)
  let n := ‖v‖
  have n₀ : 0≤n := norm_nonneg _
  have pN : ‖p‖=1 := by simp [p,Prod.norm_def]
  have qN : ‖q‖=n := by simp [q,n,Prod.norm_def]
  have pq (x y : ℝ×E) : |g x y|≤M*‖x‖*‖y‖ := by
    rw [←Real.norm_eq_abs]
    exact ((g x).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right ((g.le_opNorm x).trans
        (mul_le_mul_of_nonneg_right gB (norm_nonneg _))) (norm_nonneg _))
  have bN : |g p q|≤M*n := by simpa only [pN,qN,mul_one] using pq p q
  have dN : g q q≤M*n^2 := by
    calc
      g q q≤|g q q| := le_abs_self _
      _≤M*n*n := by simpa only [qN] using pq q q
      _=M*n^2 := by ring
  have eq : ((s v,v) : ℝ×E)=a•p+q := by ext <;> simp [p,q,a]
  have ex : g (s v,v) (s v,v)=a^2*g p p+2*a*g p q+g q q := by
    rw [eq]
    simp only [map_add,_root_.add_apply,map_smul,_root_.smul_apply,smul_eq_mul,sym q p]; ring
  have atP : a^2*g p p≤a^2*(-l) := mul_le_mul_of_nonneg_left Z (sq_nonneg a)
  have ap : a*g p q≤M*(|a| * n) := by
    calc
      a*g p q≤|a*g p q| := le_abs_self _
      _=|a| * |g p q| := abs_mul _ _
      _≤|a| * (M*n) := mul_le_mul_of_nonneg_left bN (abs_nonneg a)
      _=M*(|a| * n) := by ring
  have new : l * |a| ^ 2≤2*M*(|a| * n)+M*n^2 := by
    have L := nonneg v
    rw [ex] at L
    rw [sq_abs]
    nlinarith only [L,atP,ap,dN]
  rw [Real.norm_eq_abs]
  change |a|≤max 1 (3*M/l)*n
  by_cases low : |a|≤n
  · exact low.trans (by
      simpa only [one_mul] using (mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) (3*M/l)) n₀))
  · have a₀ : 0 < |a| := n₀.trans_lt (lt_of_not_ge low)
    have e : M*n^2≤M*(|a| * n) := mul_le_mul_of_nonneg_left
      (by simpa only [pow_two] using (mul_le_mul_of_nonneg_right (le_of_not_ge low) n₀)) M₀
    have last : (l * |a|) * |a|≤((3*M)*n) * |a| := by nlinarith only [new,e]
    have out : |a|≤(3*M/l)*n := by
      have Q := le_of_mul_le_mul_right last a₀
      have X : |a|≤(3*M*n)/l := (le_div_iff₀ lp).mpr (by linarith only [Q])
      exact X.trans_eq (by ring)
    exact out.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) n₀)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_the_true_timelike_axis_and_physical_metric_pay_their_own_spacelike_height_slope_bound
