import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Topology.Connected.Clopen

/-! C30R §7.3's normalized closed-filling continuation. The local
branch is in the same open admissible set and solves the same
nonlinear zero-mean graph equation. The only inverse in the
statement is its actual partial derivative in the graph variable. -/
namespace EMClassification.Tod4
open Set Filter Function ContinuousLinearMap
open scoped Topology
noncomputable section

variable {H L : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]

theorem stationaryGraph_implicit_local_solution
    (P : ℝ×H→L) (Good : Set (ℝ×H)) (hGo : IsOpen Good) (s : ℝ) (u : H)
    (hGood : (s,u)∈Good) (hZero : P (s,u)=0)
    (DP : ℝ×H→L[ℝ] L) (K : H ≃L[ℝ] L)
    (hDP : HasStrictFDerivAt P DP (s,u))
    (hK : DP.comp (ContinuousLinearMap.inr ℝ ℝ H)=K.toContinuousLinearMap) :
    ∃ φ : ℝ→H, φ s=u ∧ Tendsto φ (𝓝 s) (𝓝 u) ∧
      ∀ᶠ t in 𝓝 s, (t,φ t)∈Good ∧ P (t,φ t)=0 := by
  have hInv : (DP.comp (ContinuousLinearMap.inr ℝ ℝ H)).IsInvertible := by
    rw [hK]
    exact ⟨K,rfl⟩
  let φ : ℝ→H := hDP.implicitFunctionOfProdDomain hInv
  have hφ : Tendsto φ (𝓝 s) (𝓝 u) := hDP.tendsto_implicitFunctionOfProdDomain hInv
  have h₀ : φ s=u := ((hDP.eventually_apply_eq_iff_implicitFunctionOfProdDomain hInv).self_of_nhds).1 rfl
  have hEq : ∀ᶠ t in 𝓝 s,P (t,φ t)=P (s,u) :=
    hDP.eventually_apply_implicitFunctionOfProdDomain hInv
  have hPair : Tendsto (fun t => (t,φ t)) (𝓝 s) (𝓝 (s,u)) := tendsto_id.prodMk_nhds hφ
  have hg : ∀ᶠ t in 𝓝 s,(t,φ t)∈Good := hPair.eventually (hGo.eventually_mem hGood)
  refine ⟨φ,h₀,hφ,?_⟩
  filter_upwards [hEq,hg] with t hEq_t hg_t
  exact ⟨hg_t,hEq_t.trans hZero⟩

theorem stationaryGraph_parameters_open
    (P : ℝ×H→L) (Good : Set (ℝ×H)) (hGo : IsOpen Good)
    (hInv : ∀ s u,(s,u)∈Good → P (s,u)=0 →
      ∃ DP : ℝ×H→L[ℝ] L,∃ K : H≃L[ℝ] L,
        HasStrictFDerivAt P DP (s,u) ∧
        DP.comp (ContinuousLinearMap.inr ℝ ℝ H)=K.toContinuousLinearMap) :
    IsOpen {s |∃ u : H,(s,u)∈Good ∧ P (s,u)=0} := by
  apply isOpen_iff_mem_nhds.mpr
  intro s hs
  obtain ⟨u,hu,hz⟩ := hs
  obtain ⟨DP,K,hDP,hK⟩ := hInv s u hu hz
  obtain ⟨φ,_,_,hφ⟩ := stationaryGraph_implicit_local_solution P Good hGo s u hu hz DP K hDP hK
  exact hφ.mono fun t ht => ⟨φ t,ht⟩

theorem stationaryGraph_connected_parameter_continuation
    (P : ℝ×H→L) (Good : Set (ℝ×H)) (hGo : IsOpen Good)
    (hInv : ∀ s u,(s,u)∈Good → P (s,u)=0 →
      ∃ DP : ℝ×H→L[ℝ] L,∃ K : H≃L[ℝ] L,
        HasStrictFDerivAt P DP (s,u) ∧
        DP.comp (ContinuousLinearMap.inr ℝ ℝ H)=K.toContinuousLinearMap)
    (hClosed : IsClosed {s : Set.Icc (0:ℝ) 1 | ∃ u : H,(s.val,u)∈Good ∧ P (s.val,u)=0})
    (u₀ : H) (h₀ : ((0:ℝ),u₀)∈Good) (hP₀ : P (0,u₀)=0) :
    ∀ s ∈ Set.Icc (0:ℝ) 1,∃ u : H,(s,u)∈Good ∧ P (s,u)=0 := by
  let S : Set (Set.Icc (0:ℝ) 1) := {s |∃ u : H,(s.val,u)∈Good ∧ P (s.val,u)=0}
  have ho : IsOpen S :=
    (stationaryGraph_parameters_open P Good hGo hInv).preimage continuous_subtype_val
  let p : Set.Icc (0:ℝ) 1 := ⟨0,by norm_num⟩
  have hp : p∈S := ⟨u₀,h₀,hP₀⟩
  have hAll : S=univ := (show IsClopen S from ⟨hClosed,ho⟩).eq_univ ⟨p,hp⟩
  intro s hs
  have h : (⟨s,hs⟩ : Set.Icc (0:ℝ) 1)∈S := by rw [hAll];exact mem_univ _
  exact h

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.stationaryGraph_implicit_local_solution
#print axioms EMClassification.Tod4.stationaryGraph_parameters_open
#print axioms EMClassification.Tod4.stationaryGraph_connected_parameter_continuation