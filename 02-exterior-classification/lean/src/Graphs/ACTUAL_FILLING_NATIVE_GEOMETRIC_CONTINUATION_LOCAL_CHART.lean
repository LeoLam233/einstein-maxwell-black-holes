import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_BANACH_CONTINUATION_BY_PHYSICAL_BIJECTIVITY_R2

/-! The geometric solvability set uses no fixed choice of local
Banach chart throughout continuation. A new Schauder cover may
be chosen around each already smooth physical solution. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace ContinuousLinearMap
open scoped Topology
noncomputable section
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

theorem actualFilling_physical_solubility_open_from_one_local_Banach_chart
    (P : ℝ→Prop) (F : ℝ×X→Y) (s : ℝ) (u : X)
    (D : ℝ×X→L[ℝ]Y) (DF : HasStrictFDerivAt F D (s,u))
    (B : Bijective (D.comp (ContinuousLinearMap.inr ℝ ℝ X)))
    (F₀ : F (s,u)=0) (accept : ∀ᶠ z in 𝓝 (s,u),F z=0→P z.1) :
    ∀ᶠ t in 𝓝 s,P t := by
  obtain ⟨φ,_,T,H⟩ := actualFilling_same_partial_bijective_derivative_supplies_banach_local_implicit_graph
    F univ isOpen_univ s u (mem_univ _) F₀ D DF B
  have tend : Tendsto (fun t=>(t,φ t)) (𝓝 s) (𝓝 (s,u)) := tendsto_id.prodMk_nhds T
  filter_upwards [H,tend.eventually accept] with t h g
  exact g h.2

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] in
theorem actualFilling_connected_geometric_parameter_continuation
    (P : ℝ→Prop)
    (O : ∀ s∈Icc (0:ℝ) 1,P s→∀ᶠ t in 𝓝 s,P t)
    (C : IsClosed {s : Icc (0:ℝ) 1 | P s.val}) (start : P 0) :
    ∀ s∈Icc (0:ℝ) 1,P s := by
  let S : Set (Icc (0:ℝ) 1) := {s | P s.val}
  have U : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro s S'
    exact continuous_subtype_val.continuousAt.tendsto.eventually (O s.val s.property S')
  let b : Icc (0:ℝ) 1 := ⟨0,by norm_num⟩
  have h : S=univ := (show IsClopen S from ⟨C,U⟩).eq_univ ⟨b,start⟩
  intro t T
  have V : (⟨t,T⟩ : Icc (0:ℝ) 1)∈S := by rw [h];exact mem_univ _
  exact V

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_physical_solubility_open_from_one_local_Banach_chart
#print axioms EMClassification.Tod4.actualFilling_connected_geometric_parameter_continuation
