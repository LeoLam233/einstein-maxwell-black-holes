import TOD4_TOD5_S1_ACTUAL_SHRINKING_THICKENED_ARC_COMPACTNESS_RETURNS_SAME_LABELLED_LIMIT_R3

open Set Filter Function Metric TopologicalSpace
open scoped Topology BoundedContinuousFunction
namespace EMClassification.Tod4
noncomputable section

/-- Widened arcs in shrinking neighborhoods of one physically
separated compact carrier converge there. Only the physical
projection of the arcs is required to have a given common modulus. -/
theorem actualS1_projected_modulus_of_thickened_interval_arcs_yields_same_separated_label_limit
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (K C : Set X) (Kc : IsCompact K) (Cc : IsCompact C) (π : X→Y) (πc : Continuous π)
    (fiber : ∀ y∈π '' K,∃ a b : X,∀ x∈K,π x=y→x=a∨x=b)
    (a b : ℝ) (ab : a≤b) (u : ℕ→(Set.Icc a b)→ᵇX)
    (Cmem : ∀ n t,u n t∈C)
    (near : ∀ V : Set X,IsOpen V→K⊆V→∀ᶠ n in atTop,∀ t,u n t∈V)
    (proj : ∀ ε>0,∃ δ>0,∀ n s t,dist s t<δ→dist (π (u n s)) (π (u n t))<ε) :
    ∃ v : (Set.Icc a b)→ᵇX,∃ ρ : ℕ→ℕ,StrictMono ρ ∧ Tendsto (u∘ρ) atTop (𝓝 v) ∧ ∀ t,v t∈K := by
  classical
  let I := Icc a b
  let _ : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let U := fun n t=>if E:t∈I then u n ⟨t,E⟩ else u n ⟨a,le_rfl,ab⟩
  have same (n : ℕ) (t : ℝ) (T : t∈I) : U n t=u n ⟨t,T⟩ := dite_eq_left T
  have nearU (V : Set X) (Vo : IsOpen V) (KV : K⊆V) :
      ∀ᶠ n in atTop,MapsTo (U n) I V := (near V Vo KV).mono (fun n N t T=>by rw [same n t T]; exact N _)
  have Uc (n : ℕ) : ContinuousOn (U n) I := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (u n).continuous.congr (fun t=>(same n t.val t.property).symm)
  have JP : ∀ ε>0,∃ δ>0,∀ n s t,s∈I→t∈I→dist s t<δ→dist (π (U n s)) (π (U n t))<ε := by
    intro ε E
    obtain ⟨δ,δ0,P⟩ := proj ε E
    refine ⟨δ,δ0,fun n s t S T Q=>?_⟩
    rw [same n s S,same n t T]
    exact P n ⟨s,S⟩ ⟨t,T⟩ Q
  have D := actualS1_shrinking_thickened_arc_family_keeps_uniform_modulus_in_the_same_separated_source
    K Kc π πc fiber a b U nearU Uc JP
  apply actualS1_same_compact_thickened_arc_eventual_modulus_has_true_labelled_uniform_limit K C Kc Cc u Cmem near
  intro ε E
  obtain ⟨δ,δ0,P⟩ := D ε E
  refine ⟨δ,δ0,P.mono (fun n N s t Q=>?_ )⟩
  have H := N s.val t.val s.property t.property Q
  rwa [same n s.val s.property,same n t.val t.property] at H

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_projected_modulus_of_thickened_interval_arcs_yields_same_separated_label_limit