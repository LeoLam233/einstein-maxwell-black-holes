import TOD4_TOD5_S1_ACTUAL_THICKENED_REAL_INTERVAL_ARCS_HAVE_SAME_SEPARATED_LIMIT_R2
import TOD4_TOD5_S1_ACTUAL_THICKENED_UNIFORM_SOURCE_LIMIT_KEEPS_MOVING_ORIGINAL_END_BANDS_R2

open Set Filter Function Metric TopologicalSpace
open scoped Topology BoundedContinuousFunction
namespace EMClassification.Tod4
noncomputable section

/-- An actual finite widened bridge in the separated thickening
has a genuine noncollapsed limiting duration on the same compact
carrier. Both original endpoint bands are recovered in the source,
even if they share some physical projected events. -/
theorem actualS1_shrinking_widened_bridges_with_bounded_time_retain_both_true_labels
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (K C A B : Set X) (Kc : IsCompact K) (Cc : IsCompact C)
    (Ac : IsClosed A) (Bc : IsClosed B) (AB : Disjoint A B)
    (π : X→Y) (πc : Continuous π)
    (fiber : ∀ y∈π '' K,∃ a b : X,∀ x∈K,π x=y→x=a∨x=b)
    (R : ℝ) (R0 : 0≤R) :
    let I := Set.Icc (0:ℝ) R
    let z : I := ⟨0,le_rfl,R0⟩
    ∀ (u : ℕ→I→ᵇX) (d : ℕ→I),
    (∀ n t,u n t∈C) →
    (∀ V : Set X,IsOpen V→K⊆V→∀ᶠ n in atTop,∀ t,u n t∈V) →
    (∀ ε>0,∃ δ>0,∀ n s t,dist s t<δ→dist (π (u n s)) (π (u n t))<ε) →
    (∀ V : Set X,IsOpen V→A⊆V→∀ᶠ n in atTop,u n z∈V) →
    (∀ V : Set X,IsOpen V→B⊆V→∀ᶠ n in atTop,u n (d n)∈V) →
    ∃ (v : I→ᵇX) (l : I) (ρ : ℕ→ℕ),StrictMono ρ ∧
      Tendsto (u∘ρ) atTop (𝓝 v) ∧ Tendsto (d∘ρ) atTop (𝓝 l) ∧
      (∀ t,v t∈K) ∧ 0<l.val ∧ v z∈A ∧ v l∈B := by
  intro I z u d CU near P start finish
  let _ : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨l,_,α,M,T⟩ := (isCompact_univ (X:=I)).isSeqCompact (x:=d) (fun _=>mem_univ _)
  let G := u∘α
  have nearG (V : Set X) (O : IsOpen V) (KV : K⊆V) :
      ∀ᶠ n in atTop,∀ t,G n t∈V := (M.tendsto_atTop).eventually (near V O KV)
  obtain ⟨v,β,N,Cv,VK⟩ :=
    actualS1_projected_modulus_of_thickened_interval_arcs_yields_same_separated_label_limit
      K C Kc Cc π πc fiber 0 R R0 G (fun n t=>CU (α n) t) nearG (fun ε E=>by
        obtain ⟨δ,δ0,Q⟩ := P ε E
        exact ⟨δ,δ0,fun n s t H=>Q (α n) s t H⟩)
  let ρ := α∘β
  have Q : StrictMono ρ := M.comp N
  have Cv' : Tendsto (u∘ρ) atTop (𝓝 v) := Cv
  have Cl : Tendsto (d∘ρ) atTop (𝓝 l) := T.comp N.tendsto_atTop
  have hvz : v z∈A := actualS1_same_thickened_uniform_source_limit_keeps_its_moving_end_in_original_band
    (u∘ρ) v Cv' (fun _=>z) z tendsto_const_nhds A Ac
    (fun V O AV=>Q.tendsto_atTop.eventually (start V O AV))
  have hvL : v l∈B := actualS1_same_thickened_uniform_source_limit_keeps_its_moving_end_in_original_band
    (u∘ρ) v Cv' (d∘ρ) l Cl B Bc (fun V O BV=>Q.tendsto_atTop.eventually (finish V O BV))
  have L0 : 0<l.val := by
    by_contra! E
    have H : l=z := Subtype.ext (le_antisymm E l.property.1)
    rw [H] at hvL
    exact Set.disjoint_left.mp AB hvz hvL
  exact ⟨v,l,ρ,Q,Cv',Cl,VK,L0,hvz,hvL⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_shrinking_widened_bridges_with_bounded_time_retain_both_true_labels
