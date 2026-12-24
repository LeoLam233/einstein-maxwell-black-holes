import TOD4_DEGENERATE_END_ACTUAL_NH_DENSITY_COMPACT_WEAK_TESTS_R2
import integration_tod3.SpinActualCompactCoreTransfer

/-! Close the smooth normalized candidate class in the same
strong L² topology. Tests act on the scalar after physical
integration by parts, so they remain closed there without
first installing a new Hessian or pointwise derivative. -/
namespace EMClassification.Tod4
open Set Filter Function Metric
open EMClassification.Tod3.SpinCompactness
open scoped Topology
noncomputable section

theorem actualNH_same_strong_precompact_trial_closure_is_compact
    {X : Type*} [MetricSpace X] (K : Set X)
    (ε : ℕ→ℝ) (ε₀ : ∀ n,0<ε n) (εt : Tendsto ε atTop (𝓝 0))
    (trial : ∀ u : ℕ→X,(∀ n,u n∈K)→∃ z : X,∃ r : ℕ→ℕ,StrictMono r ∧
      Tendsto (u∘r) atTop (𝓝 z)) :
    IsCompact (closure K) := by
  have seq : IsSeqCompact (closure K) := by
    intro u U
    choose v hv err using fun n=>Metric.mem_closure_iff.mp (U n) (ε n) (ε₀ n)
    have tE : Tendsto (fun n=>dist (u n) (v n)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds εt
        (fun _=>dist_nonneg) (fun n=>(err n).le)
    obtain ⟨z,r,R,V⟩ := trial v hv
    have zK : z∈closure K := isClosed_closure.mem_of_tendsto V
      (Eventually.of_forall (fun n=>subset_closure (hv (r n))))
    exact ⟨z,zK,r,R,actual_strong_subseq_of_vanishing_core_error u v r z R tE V⟩
  exact seq.isCompact

theorem actualNH_same_Sobolev_trial_finite_tests_yield_nonzero_scalar
    {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (K : Set X)
    (ε : ℕ→ℝ) (ε₀ : ∀ n,0<ε n) (εt : Tendsto ε atTop (𝓝 0))
    (trial : ∀ u : ℕ→X,(∀ n,u n∈K)→∃ z : X,∃ r : ℕ→ℕ,StrictMono r ∧
      Tendsto (u∘r) atTop (𝓝 z))
    (unit : ∀ x∈K,‖x‖=1)
    (test : ι→X→L[ℝ]ℝ)
    (finite : ∀ t : Finset ι,∃ v∈K,∀ i∈t,test i v=0) :
    ∃ v : X,‖v‖=1 ∧ ∀ i,test i v=0 := by
  have Kc := actualNH_same_strong_precompact_trial_closure_is_compact K ε ε₀ εt trial
  have F (t : Finset ι) : ∃ v∈closure K,∀ i∈t,test i v=0 := by
    obtain ⟨v,V,H⟩ := finite t
    exact ⟨v,subset_closure V,H⟩
  obtain ⟨v,V,T⟩ := actualNH_same_compact_density_candidates_have_common_weak_solution (closure K) Kc test F
  have KN : closure K⊆{x : X | ‖x‖=1} :=
    closure_minimal unit (isClosed_eq continuous_norm continuous_const)
  exact ⟨v,KN V,T⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNH_same_strong_precompact_trial_closure_is_compact
#print axioms EMClassification.Tod4.actualNH_same_Sobolev_trial_finite_tests_yield_nonzero_scalar
