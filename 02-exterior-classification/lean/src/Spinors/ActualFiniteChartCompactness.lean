import integration_tod3.SpinActualCompactCoreTransfer

/-! Finite-chart diagonal for the whole core, preserving one and the
same original sequence for every chart and field component. -/
namespace EMClassification.Tod3.SpinCompactness
open Filter
open scoped Topology
noncomputable section

theorem actual_finite_chartStrong_diagonal
    {I : Type*} [Finite I] {X : I→Type*} [∀ i,TopologicalSpace (X i)]
    (u : ℕ→∀ i,X i)
    (localCompact : ∀ i (r : ℕ→ℕ),StrictMono r →
      ∃ (q : ℕ→ℕ) (z : X i),StrictMono q ∧
        Tendsto (fun n=>u (r (q n)) i) atTop (𝓝 z)) :
    ∃ (r : ℕ→ℕ) (z : ∀ i,X i),StrictMono r ∧ Tendsto (u ∘ r) atTop (𝓝 z) := by
  classical
  let _ := Fintype.ofFinite I
  have A (s : Finset I) : ∃ r : ℕ→ℕ,StrictMono r ∧
      ∀ i∈s,∃ z : X i,Tendsto (fun n=>u (r n) i) atTop (𝓝 z) := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨id,strictMono_id,fun _ hf=>False.elim (Finset.notMem_empty _ hf)⟩
    | @insert i s ni IH =>
      obtain ⟨r,ro,rd⟩ := IH
      obtain ⟨q,z,qo,qd⟩ := localCompact i r ro
      refine ⟨r ∘ q,ro.comp qo,?_⟩
      intro a ha
      rcases Finset.mem_insert.mp ha with e|ha
      · subst a
        exact ⟨z,qd⟩
      · obtain ⟨y,yd⟩ := rd a ha
        exact ⟨y,yd.comp qo.tendsto_atTop⟩
  obtain ⟨r,ro,rd⟩ := A Finset.univ
  choose z hz using fun i=>rd i (Finset.mem_univ i)
  exact ⟨r,z,ro,tendsto_pi_nhds.mpr hz⟩

#print axioms actual_finite_chartStrong_diagonal
end
end EMClassification.Tod3.SpinCompactness

