import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_BANACH_CONTINUATION_BY_PHYSICAL_BIJECTIVITY_R2

/-! An open shooting chart produces true, not projected, zeroes
of the physical nonlinear residual. Auxiliary Banach-space
values away from the receiving neighborhood are immaterial. -/
namespace EMClassification.Tod4
open Set Filter Function ContinuousLinearMap
open scoped Topology
noncomputable section
variable {X Y A : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [Zero A]

theorem actualFilling_local_branch_retains_true_unprojected_residual
    (F : ℝ×X→Y) (D : ℝ×X→L[ℝ]Y) (P : Y→A) (P₀ : P 0=0) (Pj : Injective P)
    (R : ℝ×X→A) (S : ℝ×X→Prop) (t : ℝ) (u : X)
    (hD : HasStrictFDerivAt F D (t,u))
    (hB : Bijective (D.comp (ContinuousLinearMap.inr ℝ ℝ X)))
    (same : ∀ᶠ p in 𝓝 (t,u),P (F p)=R p ∧ S p) (init : R (t,u)=0) :
    ∃ v : ℝ→X,v t=u ∧ Tendsto v (𝓝 t) (𝓝 u) ∧
      ∀ᶠ s in 𝓝 t,S (s,v s) ∧ R (s,v s)=0 := by
  let Good : Set (ℝ×X) := interior {p|P (F p)=R p ∧ S p}
  have initial : (t,u)∈Good := mem_interior_iff_mem_nhds.mpr same
  have g : Good ⊆ {p | P (F p)=R p ∧ S p} := interior_subset
  have z : F (t,u)=0 := Pj ((g initial).1.trans (init.trans P₀.symm))
  obtain ⟨v,v₀,V,E⟩ :=
    actualFilling_same_partial_bijective_derivative_supplies_banach_local_implicit_graph
      F Good isOpen_interior t u initial z D hD hB
  refine ⟨v,v₀,V,?_⟩
  filter_upwards [E] with s W
  have h := g W.1
  exact ⟨h.2,h.1.symm.trans ((congrArg P W.2).trans P₀)⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_local_branch_retains_true_unprojected_residual
