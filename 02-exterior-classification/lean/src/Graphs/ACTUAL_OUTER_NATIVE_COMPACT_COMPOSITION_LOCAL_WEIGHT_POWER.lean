import TOD4_GRAPH_ACTUAL_OUTER_NATIVE_COMPACT_CHAIN_COMPLEX_FACTORS

open Set Filter Function Metric
open scoped Topology ContDiff BigOperators
namespace EMClassification.Tod4
noncomputable section

/-- A compact range bounds the true nonlinear coefficient's outer
derivatives independently of both the point and the entering source
jet price. The local multiplier can therefore be the actual inverse
radius of each point, rather than a fixed unweighted norm. -/
theorem actualOuter_native_compact_composition_pays_pointwise_radial_powers
    {E V F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : V→F) (O K : Set V) (Oo : IsOpen O) (Kc : IsCompact K) (KO : K⊆O)
    (S : ContDiffOn ℝ ∞ G O) (n : ℕ) :
    ∃ C>0,∀ (P : E→V) (U : Set E) (x : E) (D : ℝ),
      IsOpen U→x∈U→P x∈K→MapsTo P U O→ContDiffOn ℝ ∞ P U→
      (∀ j,1≤j→j≤n→‖iteratedFDeriv ℝ j P x‖≤D^j) →
      ‖iteratedFDeriv ℝ n (G∘P) x‖≤n.factorial*C*D^n := by
  have bound (j : ℕ) : ∃ C≥0,∀ z∈K,‖iteratedFDeriv ℝ j G z‖≤C := by
    have L : ContinuousOn (iteratedFDeriv ℝ j G) O :=
      ContinuousOn.continuousOn_iteratedFDeriv S Oo (by simp)
    obtain ⟨C,CC⟩ := Kc.exists_bound_of_continuousOn (L.mono KO)
    exact ⟨max C 0,le_max_right _ _,fun z hz=>(CC z hz).trans (le_max_left _ _)⟩
  choose C C0 B using bound
  let A := 1+∑ j ∈ Finset.range (n+1),C j
  have A0 : 0<A := by
    dsimp only [A]
    exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _=>C0 j)
  have cap (k : ℕ) (K : k≤n) : C k≤A :=
    (Finset.single_le_sum (fun j _=>C0 j) (Finset.mem_range.mpr (Nat.lt_succ_of_le K))).trans
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨A,A0,fun P U p D hO hp PK PU SC PJ=>?_⟩
  have PS : ContDiffAt ℝ ∞ P p := SC.contDiffAt (hO.mem_nhds hp)
  have Gp : ContDiffAt ℝ ∞ G (P p) := S.contDiffAt (Oo.mem_nhds (KO PK))
  have Cp : ContDiffAt ℝ ∞ (G∘P) p := Gp.comp p PS
  have PA (j : ℕ) (j₁ : 1≤j) (j₂ : j≤n) :
      ‖iteratedFDerivWithin ℝ j P U p‖≤D^j := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hO.uniqueDiffOn (PS.of_le (by simp)) hp]
    exact PJ j j₁ j₂
  have GA (j : ℕ) (J : j≤n) :
      ‖iteratedFDerivWithin ℝ j G O (P p)‖≤A := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv Oo.uniqueDiffOn (Gp.of_le (by simp)) (KO PK)]
    exact (B j (P p) PK).trans (cap j J)
  have H := norm_iteratedFDerivWithin_comp_le S SC (n:=n) (by simp)
    Oo.uniqueDiffOn hO.uniqueDiffOn PU hp GA PA
  rwa [iteratedFDerivWithin_eq_iteratedFDeriv hO.uniqueDiffOn (Cp.of_le (by simp)) hp] at H

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_native_compact_composition_pays_pointwise_radial_powers

