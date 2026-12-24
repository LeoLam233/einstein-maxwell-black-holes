import TOD4_SCHAUDER_ACTUAL_COMPACT_SMOOTH_HOLDER_R3

/-! A finite set of true axis words has one common smaller
radius and one positive Hölder exponent. Nothing passes to a
countable intersection of shrinking neighborhoods. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraph_closedBall_Calpha_shrink_and_lower_exponent
    (z : SpaceModel) (R r α β C : ℝ) (rR : r≤R) (r₁ : r≤1/2)
    (hα : 0<α) (hβ : 0<β) (βα : β≤α) (hC : 0≤C)
    (f : SpaceModel→ℝ) (F : ActualGraphLocalScalarHolderBound (closedBall z R) α C f) :
    ActualGraphLocalScalarHolderBound (closedBall z r) β C f := by
  have s : closedBall z r⊆closedBall z R := closedBall_subset_closedBall rR
  refine ⟨fun x hx=>F.1 x (s hx),?_⟩
  intro x hx y hy
  have d := actualGraph_compact_ball_diameter_at_most_one z r r₁ x hx y hy
  have p : ‖x-y‖^α≤‖x-y‖^β := by
    by_cases e : ‖x-y‖=0
    · rw [e,Real.zero_rpow hα.ne',Real.zero_rpow hβ.ne']
    · exact Real.rpow_le_rpow_of_exponent_ge
        (lt_of_le_of_ne (norm_nonneg _) (Ne.symm e)) d βα
  exact (F.2 x (s hx) y (s hy)).trans (mul_le_mul_of_nonneg_left p hC)

theorem actualGraph_finite_common_Holder_on_small_ball
    {ι : Type*} (z : SpaceModel) (t : ℝ) (ht : 0<t) (f : ι→SpaceModel→ℝ)
    (s : Finset ι)
    (E : ∀ i∈s,∃ R>0,∃ α C : ℝ,0<α ∧ α<1 ∧ 0≤C ∧
      ActualGraphLocalScalarHolderBound (closedBall z R) α C (f i)) :
    ∃ R>0,R≤t ∧ R≤1/2 ∧ ∃ α C : ℝ,0<α ∧ α<1 ∧ 0≤C ∧
      ∀ i∈s,ActualGraphLocalScalarHolderBound (closedBall z R) α C (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨min t (1/2),lt_min ht (by norm_num),min_le_left _ _,min_le_right _ _,
      1/2,0,by norm_num,by norm_num,le_rfl,by simp⟩
  | @insert i s _hi ih =>
    obtain ⟨R,hR,Rt,R₁,α,C,hα,hα₁,hC,F⟩ := ih (fun j hj=>E j (Finset.mem_insert_of_mem hj))
    obtain ⟨r,hr,β,B,hβ,_hβ₁,hB,I⟩ := E i (Finset.mem_insert_self _ _)
    let R' := min R r
    let α' := min α β
    have Rn : 0<R' := lt_min hR hr
    have R₀ : R'≤R := min_le_left _ _
    have R₁' : R'≤1/2 := R₀.trans R₁
    have αn : 0<α' := lt_min hα hβ
    refine ⟨R',Rn,R₀.trans Rt,R₁',α',C+B,αn,(min_le_left _ _).trans_lt hα₁,add_nonneg hC hB,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with h|h
    · subst j
      exact actualGraph_Holder_local_mono_constant _ α' B (C+B) (le_add_of_nonneg_left hC) _
        (actualGraph_closedBall_Calpha_shrink_and_lower_exponent z r R' β α' B (min_le_right _ _) R₁'
          hβ αn (min_le_right _ _) hB _ I)
    · exact actualGraph_Holder_local_mono_constant _ α' C (C+B) (le_add_of_nonneg_right hB) _
        (actualGraph_closedBall_Calpha_shrink_and_lower_exponent z R R' α α' C R₀ R₁'
          hα αn (min_le_left _ _) hC _ (F j h))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_closedBall_Calpha_shrink_and_lower_exponent
#print axioms EMClassification.Tod4.actualGraph_finite_common_Holder_on_small_ball