import TOD4_GRAPH_ACTUAL_FILLING_COMPACT_PHYSICAL_DIVERGENCE_R2

/-! A fixed compact chart test localizes every written component
of the same exact energy. Even if the other coefficients are
only defined on the actual chart, the compact product with the
first derivative of the test is globally smooth and supported
inside the same physical chart. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualFilling_written_energy_test_compact_and_smooth
    (O : Opens SpaceModel) (φ : SpaceModel→ℝ) (T : SmoothLocalTest O φ)
    (a : Ix3→Ix3→SpaceModel→ℝ) (C : ∀ i j,ContDiffOn ℝ ∞ (a i j) O) :
    let W := fun x=>∑ i : Ix3,∑ j : Ix3,a i j x*chartDirectional (endUnitAxis i) φ x
    SmoothLocalTest O W ∧ tsupport W⊆tsupport φ := by
  intro W
  let P := fun i j x=>a i j x*chartDirectional (endUnitAxis i) φ x
  have pT (i j : Ix3) : SmoothLocalTest O (P i j) := by
    let q := chartDirectional (endUnitAxis i) φ
    have E := actualFilling_written_local_current_compact_cutoff O q (fun j=>a i j)
      (T.directional (endUnitAxis i)) (C i) j
    have F : q*a i j=P i j := by
      funext x
      change q x*a i j x=a i j x*q x
      exact mul_comm _ _
    exact F ▸ E
  have support (i j : Ix3) : tsupport (P i j)⊆tsupport φ :=
    tsupport_mul_subset_right.trans (tsupport_fderiv_apply_subset ℝ (endUnitAxis i))
  have Wsup : tsupport W⊆tsupport φ := by
    apply closure_minimal _ (isClosed_tsupport φ)
    intro x hx
    by_contra hn
    apply hx
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    change P i j x=0
    exact image_eq_zero_of_notMem_tsupport (fun h=>hn (support i j h))
  have sumSmooth (f : Ix3→SpaceModel→ℝ) (Q : ∀ i,ContDiff ℝ ∞ (f i))
      (S : Finset Ix3) : ContDiff ℝ ∞ (fun x=>∑ i ∈ S,f i x) := by
    classical
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact contDiff_const
    | insert a S ha hS =>
      have E : (fun x=>∑ i ∈ insert a S,f i x)=(fun x=>f a x+∑ i ∈ S,f i x) := by
        funext x
        exact Finset.sum_insert ha
      rw [E]
      exact (Q a).add hS
  have Wc : ContDiff ℝ ∞ W :=
    sumSmooth (fun i x=>∑ j : Ix3,P i j x)
      (fun i=>sumSmooth (P i) (fun j=>(pT i j).1) Finset.univ) Finset.univ
  exact ⟨⟨Wc,T.2.1.of_isClosed_subset (isClosed_tsupport _) Wsup,Wsup.trans T.2.2⟩,Wsup⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_written_energy_test_compact_and_smooth
