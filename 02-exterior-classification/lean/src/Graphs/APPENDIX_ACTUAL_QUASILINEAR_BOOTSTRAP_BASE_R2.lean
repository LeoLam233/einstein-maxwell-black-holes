import TOD4_GRAPH_APPENDIX_ACTUAL_TRUE_QUASILINEAR_SMOOTH_R3

/-! The certified C²,α endpoint supplies precisely the initial
finite-word regularity for the higher-order induction. All slots
are genuine axis derivatives of the same original solution. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace Matrix
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualGraph_same_C2_Holder_Hessian_starts_true_word_bootstrap
    (u : SpaceModel→ℝ) (z : SpaceModel)
    (ρ α C : ℝ) (ρ₀ : 0<ρ) (α₀ : 0<α) (α₁ : α<1) (C₀ : 0≤C)
    (uC : ContDiffOn ℝ 2 u (ball z ρ))
    (HH : ∀ i j,ActualGraphLocalScalarHolderBound (ball z ρ) α C (fun x=>graphCoreHessian u x i j)) :
    ActualGraphLocalWordHolder u 2 z := by
  let Ω : Opens SpaceModel := ⟨ball z ρ,isOpen_ball⟩
  suffices H : ∀ I : List Ix3,I.length≤2→∃ R>0,∃ β B : ℝ,0<β ∧ β<1 ∧ 0≤B ∧
      ActualGraphLocalScalarHolderBound (closedBall z R) β B (actualGraphIteratedAxisDerivative I u) by
    obtain ⟨R,R₀,_,_,β,B,β₀,β₁,B₀,b⟩ :=
      actualGraph_actual_word_common_local_Holder z ρ ρ₀ 2 u H
    exact ⟨R,R₀,β,B,β₀,β₁,B₀,b⟩
  intro I hi
  by_cases i₁ : I.length≤1
  · have l : (I.length:WithTop ENat)+1≤2 := by
      have h : (I.length:WithTop ENat)≤1 := by exact_mod_cast i₁
      exact (add_le_add_left h 1).trans (by norm_num)
    exact actualGraph_local_C1_gives_one_Holder z ρ ρ₀ _ (actualGraph_original_axis_word_regular Ω I u 1 (uC.of_le l))
  · cases I with
    | nil => simp at i₁
    | cons i I =>
      cases I with
      | nil => simp at i₁
      | cons j I =>
        have n : I.length=0 := by
          simp only [List.length_cons] at hi
          omega
        have b : I=[] := List.length_eq_zero_iff.mp n
        subst I
        refine ⟨ρ/2,half_pos ρ₀,α,C,α₀,α₁,C₀,?_⟩
        exact actualGraph_local_Holder_mono_domain _ _
          (closedBall_subset_ball (half_lt_self ρ₀)) α C _ (HH i j)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_same_C2_Holder_Hessian_starts_true_word_bootstrap
