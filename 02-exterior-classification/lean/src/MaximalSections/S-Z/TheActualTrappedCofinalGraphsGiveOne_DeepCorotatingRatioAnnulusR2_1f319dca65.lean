import C30RTod5TheOneOriginalFilledEndIsTrappedByItsActualOppositePhysicalBarriersFromOnlyTheTrueRetainedRimsR2
import TOD4_TOD5_GRAPH_ACTUAL_THE_TRUE_DEGENERATE_HEIGHT_BARRIER_PAYS_ONE_VANISHING_HEIGHT_IN_ALL_COROTATING_SCALED_ROOMS_R3

namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- The cofinal maximal heights have a single vanishing bound in their
actual uncut fixed-ratio regraphings, even when the doubled filling
varies with the truncation. The unscaled power height is obtained
from the genuine opposite barrier curvatures and the retained rim
values, not assumed of the maximal heights. The same powers appear
because the smooth signed cap kept the actual exterior values. -/
theorem c30rTod5_the_same_retained_rim_barriers_buy_a_common_vanishing_scaled_height_for_all_actual_cofinal_graph_representatives
    {J I A : Type*} {X : J→Type*} [∀ j,TopologicalSpace (X j)]
    (F : Filter J) (e : J→ℝ) (eT : Tendsto e F (𝓝 0))
    (U BLower BUpper : ∀ j,X j→ℝ)
    (K : ∀ j,Set (X j)) (point : ∀ j,I→A→X j)
    (radius scaledHeight : J→I→A→ℝ)
    (B L p r₀ c : ℝ) (B₀ : 0≤B) (L₀ : 0≤L) (p₀ : 0<p) (p₁ : p<1)
    (r₀p : 0<r₀) (c₀ : 0<c)
    (ready : ∀ᶠ j in F,0<e j ∧ e j≤1 ∧
      IsCompact (K j) ∧ ContinuousOn (U j) (K j) ∧
      ContinuousOn (BLower j) (K j) ∧ ContinuousOn (BUpper j) (K j) ∧
      (∀ x∈K j,x∈frontier (K j)→BLower j x≤U j x ∧ U j x≤BUpper j x) ∧
      (∀ x∈interior (K j),Nonempty (C30RTod5OnePhysicalTwoBarrierRoom (U j) (BLower j) (BUpper j) x)) ∧
      ∀ i a,let x := point j i a
        let r := e j*radius j i a
        x∈K j ∧ c≤radius j i a ∧ scaledHeight j i a=e j*U j x ∧
        BUpper j x=B+L*(r^(-p)-r₀^(-p)) ∧
        BLower j x= -(B+L*(r^(-p)-r₀^(-p)))) :
    ∃ b : J→ℝ,Tendsto b F (𝓝 0) ∧ ∀ᶠ j in F,∀ i a,|scaledHeight j i a|≤b j := by
  let t (j : J) (i : I) (a : A) := U j (point j i a)
  apply actualGraph_same_original_degenerate_barrier_gives_a_single_vanishing_bound_for_all_scaled_regraph_heights
    F e eT radius t scaledHeight (B+L) c p (add_nonneg B₀ L₀) c₀ p₀ p₁
  filter_upwards [ready] with j J₀
  obtain ⟨ep,e₁,KC,UC,LC,BC,rim,rooms,reads⟩ := J₀
  have trapped := c30rTod5_the_entire_same_filled_end_height_is_between_its_true_physical_barriers_without_a_seam_boundary
    (K j) KC (U j) (BLower j) (BUpper j) UC LC BC rim rooms
  refine ⟨ep,e₁,?_⟩
  intro i a
  let x := point j i a
  let r := e j*radius j i a
  obtain ⟨xK,cy,scale,bUp,bLo⟩ := reads i a
  refine ⟨cy,?_,scale⟩
  have rp : 0<r := mul_pos ep (c₀.trans_le cy)
  have P : B+L*(r^(-p)-r₀^(-p))≤(B+L)*(1+r^(-p)) := by
    calc
      _≤B+L*r^(-p) := by
        have H := mul_le_mul_of_nonneg_left
          (sub_le_self (r^(-p)) (Real.rpow_nonneg r₀p.le (-p))) L₀
        linarith only [H]
      _≤_ := by nlinarith only [L₀,mul_nonneg B₀ (Real.rpow_nonneg rp.le (-p))]
  obtain ⟨low,up⟩ := trapped x xK
  change BLower j x≤t j i a at low
  change t j i a≤BUpper j x at up
  rw [bLo] at low
  rw [bUp] at up
  exact abs_le.mpr ⟨(neg_le_neg P).trans low,up.trans P⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_retained_rim_barriers_buy_a_common_vanishing_scaled_height_for_all_actual_cofinal_graph_representatives