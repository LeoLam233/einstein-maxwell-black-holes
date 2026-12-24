import TOD4_GRAPH_ACTUAL_VERTICAL_SAME_CONORMAL_R6

/-! The old stationary and tilted graph normal are the same
unit future vector written in different coordinates.
Only positive proportionality of the two actual conormals
is used; the tilted vertical need not be Killing. -/
namespace EMClassification.Tod4
open Set Function ContinuousLinearMap
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem actualGraph_tilted_unit_normal_and_Killing_lapse_are_same_under_true_chart
    (G G' : E→L[ℝ]E→L[ℝ]ℝ) (J : E≃L[ℝ]E)
    (n n' T T' : E) (a a' : E→L[ℝ]ℝ)
    (r r' c : ℝ) (r₀ : 0<r) (r₀' : 0<r') (c₀ : 0<c)
    (changeMetric : ∀ v w,G' v w=G (J v) (J w))
    (nondegenerate : ∀ v,G v=0→v=0)
    (changeCovector : ∀ v,a' v=c*a (J v))
    (normal : ∀ v,G n v= -a v/r)
    (normal' : ∀ v,G' n' v= -a' v/r')
    (unit : G n n= -1) (unit' : G' n' n'= -1)
    (sameT : J T'=T) :
    J n'=n ∧ -G' n' T'= -G n T := by
  let m := c*r/r'
  have m₀ : 0<m := div_pos (mul_pos c₀ r₀) r₀'
  have E' (v : E) : G (J n') (J v)=m*G n (J v) := by
    rw [←changeMetric,normal',changeCovector,normal]
    unfold m
    field_simp [r₀.ne',r₀'.ne']
  have EV (v : E) : G (J n') v=m*G n v := by
    obtain ⟨w,rfl⟩ := J.surjective v
    exact E' w
  have Z : G (J n'-m • n)=0 := by
    ext v
    rw [map_sub,map_smul,_root_.sub_apply,smul_apply,smul_eq_mul,zero_apply,EV,sub_self]
  have eq : J n'=m • n := sub_eq_zero.mp (nondegenerate _ Z)
  have U := unit'
  rw [changeMetric,eq] at U
  have left : G (m • n)=m • G n := map_smul G m n
  have right : G n (m • n)=m • G n n := map_smul (G n) m n
  rw [left,_root_.smul_apply,right,unit] at U
  have m₁ : m=1 := by
    have h : m^2=1 := by
      change m*(m*(-1))= -1 at U
      nlinarith only [U]
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans (one_pow (2:ℕ)).symm)).resolve_right
      (by linarith only [m₀])
  have A : J n'=n := by rw [eq,m₁,one_smul]
  exact ⟨A,by rw [changeMetric,A,sameT]⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_tilted_unit_normal_and_Killing_lapse_are_same_under_true_chart
